"""Verify the constants in the actual-host finite sampling window."""

from fractions import Fraction as Q
import json
from pathlib import Path
import sys
from typing import NamedTuple

CD3 = Path(__file__).resolve().parent / "cd3"
sys.dont_write_bytecode = True
sys.path.insert(0, str(CD3))
from verify_nested import log_interval


class Window(NamedTuple):
    profile: int
    density: str
    height: str
    lower_density: str
    upper_density: str
    epsilon: str
    beta: str
    factor: int
    lower_base: str
    upper_base: str


HOST_EXPONENT = Q("1.24721613")
WINDOWS = (
    Window(196, "0.506249001", "1.243067056982", "0.4812", "0.5188",
           "0.12", "1.45", 400, "1.405", "1.53"),
    Window(345, "0.504999001", "1.244515301922", "0.48499", "0.51501",
           "0.1", "1.44", 650, "1.407", "1.51"),
    Window(475, "0.500009001", "1.247213786907", "0.4999729", "0.5000271",
           "0.00016", "1.414254", 592_000, "1.4142008", "1.41434"),
)


def verify_window(window, profile):
    p, z = Q(window.density), Q(window.height)
    assert Q(profile["p"]) == p
    xs, ys = (list(map(Q, profile[key])) for key in ("xs", "ys"))
    assert [y for x, y in zip(xs, ys, strict=True) if x == 1] == [z]
    assert z < HOST_EXPONENT

    lower_density, upper_density = Q(window.lower_density), Q(window.upper_density)
    beta, epsilon = Q(window.beta), Q(window.epsilon)
    lower_base, upper_base = Q(window.lower_base), Q(window.upper_base)
    half = Q(1, 2)
    assert window.factor > 0 and 0 < epsilon < 1
    assert 0 < lower_density < half - 3 * (p - half)
    assert half + 3 * (p - half) < upper_density < 1

    density_cost = log_interval(2 / lower_density)[1]
    assert density_cost / (window.factor * (1 - epsilon)) < HOST_EXPONENT - z

    log_beta_lower, log_beta_upper = log_interval(beta)
    upper_color_cost = log_interval(1 / upper_density)[1]
    log_density_ratio = log_interval(upper_density / lower_density)[1]
    assert log_density_ratio / 2 < epsilon * log_beta_lower - epsilon**2 * upper_color_cost / 2
    assert log_density_ratio / 2 < log_beta_lower - upper_color_cost / 2

    assert log_beta_upper / (1 - epsilon) < log_interval(upper_base)[0]
    assert lower_base**2 * p < 1


def main():
    if not __debug__:
        raise SystemExit("Run without -O so all assertions are checked.")
    nested = json.loads((CD3 / "nested.json").read_text())
    improved = json.loads((CD3 / "improved_diagonal.json").read_text())
    assert HOST_EXPONENT < Q(improved["diagonal"]["exponent"])
    for window in WINDOWS:
        verify_window(window, nested["profiles"][window.profile]["profile"])
        print(f"Profile {window.profile}: verified t <= h/{window.factor} "
              f"with bases {window.lower_base} and {window.upper_base}.")


if __name__ == "__main__":
    main()
