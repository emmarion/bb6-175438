From L3 Require Import d0_to_e18_cycle d25_to_s5_absorb e9_to_e16_pi r2_to_r6_sym r_to_t_count.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_round lin3b1_jump lin3e94_reg.
Import lin3r_round lin3t_round lin3b1_jump lin3r13_psi.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require lin3e9_inv.
Import lin3e9_unit lin3e9_inv lin3e20_zone.
From Coq Require Import Znumtheory Zpow_facts.
Import lin3e27_merge.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition walkS l Bs (aw:N) (Rr:side) :=
  ls l (btoks Bs) {{C}}> [S1] *> [S0]^^(N.to_nat aw) *> Rr.

Definition demand P rho := usedFN (FE (PEof P) tE) rho rho.
Definition debit P r := 128 * 4 ^ Z.of_nat P * r + PEc (S P) (KR P) - psi (FE (PEof P) tE) 0.
Lemma walkS_chr l Bs aw Rr k : N.to_nat aw = S (S k) ->
  walkS l Bs aw Rr = lin3t_round.CHr l (btoks Bs) (repeat Tp (S k)) Rr.
Proof. intro E. unfold walkS, lin3t_round.CHr. rewrite E, lin3d40_hp.rs_rep. reflexivity. Qed.
