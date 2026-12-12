Institution reports card charges as positive and payments as negative (inverted).
Without `simplefin-invert: TRUE` on the `open`, amounts import as-is and the statement
balance check fails; with it, every amount and the balance are negated.
