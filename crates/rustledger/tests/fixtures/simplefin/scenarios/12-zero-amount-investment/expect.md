Zero-amount transaction: skip with a note (a zero posting carries no money and
Beancount entries need a balancing leg). Holdings: `cost_basis` is TOTAL, `purchase_price`
is per unit; holdings are out of scope for #3397 but must parse without error.
