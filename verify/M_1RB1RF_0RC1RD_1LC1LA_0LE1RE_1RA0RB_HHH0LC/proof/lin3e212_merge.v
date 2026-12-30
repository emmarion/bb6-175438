From L3 Require Import b2_to_s3_walk c4_to_e30_gen d0_to_e18_cycle d18_to_d26_hand d25_to_s5_absorb e15_to_e17_bval
 e21_to_e196_balance e27_to_e38_up e28_to_e28_merge e35_to_e702_origin e38_to_e239_charge e78_to_e89_e83 e83_to_e105_model e89_to_e493_accept
 e89_to_e701_range e9_to_e16_pi r2_to_r6_sym r_to_t_count.
From BusyCoq Require BB62 Helper TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3e35_kap.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d25_train lin3d28_dd lin3r13_psi lin3e17_val lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require lin3e9_inv.
Import lin3e36_res lin3e78_old lin3e36_resK lin3e16_res lin3e13_turn lin3e9_unit lin3e9_inv lin3e83_law lin3r19_jump lin3e89_pop lin3e89_climb
 lin3e92_crossz lin3e20_asc lin3e20_zone.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require lin3e94_reg.
Import lin3e27_merge lin3e35_size lin3e92_inv lin3e94_reg lin3e28_merge lin3e28_free lin3e104_cst lin3e212_cost.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition walkS l Bs (aw:N) (Rr:side) :=
  ls l (btoks Bs) {{C}}> [S1] *> [S0]^^(N.to_nat aw) *> Rr.
Definition trainS P g R := trainR (map N.to_nat (dtsN P)) (Dd *> [S0]^^(N.to_nat g) *> R).
Definition demand P rho := usedFN (FE (PEof P) tE) rho rho.
Definition debit P r := 128 * 4 ^ Z.of_nat P * r + PEc (S P) (KR P) true - psi (FE (PEof P) tE) 0.
Lemma walkS_chr l Bs aw Rr k : N.to_nat aw = S (S k) ->
  walkS l Bs aw Rr = lin3w_wipe.CHr l (btoks Bs) (repeat Tp (S k)) Rr.
Proof. intro E. unfold walkS, lin3w_wipe.CHr. rewrite E, lin3d40_hp.rs_rep. reflexivity. Qed.
