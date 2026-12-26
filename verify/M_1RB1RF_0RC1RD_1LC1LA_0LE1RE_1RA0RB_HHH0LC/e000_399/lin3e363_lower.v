From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap lin3e36_res.
Import ListNotations.
From L3 Require Import lin3e17_law lin3e213_train lin3e212_merge lin3e20_zone lin3e92_crossz lin3e219_cost lin3e92_inv lin3e362_place lin3e362_gate lin3e220_merge lin3e38_lvk lin3e38_sz lin3e39_sz lin3e104_cst lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma positive_price ka a : (3<=ka)%nat -> can_enter ka a -> 0<=price10 ka a.
Proof.
 intros H (_ & V & D). rewrite (capK_L ka H) in D.
 pose proof (kr_max ka H). pose proof (lin3e17_law.LpN_Z (PK ka)) as U.
 pose proof (lin3e38_lvk.p4_lin (PK ka) ltac:(unfold PK;pose proof (PZ ka H); pose proof (lZ ka H);lia)) as X.
 rewrite <-p4_eq,fourS in U. rewrite <-p4_eq in X. unfold price10,remT. lia.
Qed.
Lemma charge_floor ka i : (3<=ka)%nat ->
 let q:=PK ka in let x:=p4 q in
 4096*(x*x)+1920*x*remT ka i 3-6000*x<=15*billM ka i 3.
Proof.
 intros H q x.
 destruct (szPL ka 0 H) as (R & S1 & _). change (RegSz q) in R. change (ChSz q) in S1.
 pose proof (OG_R _ R) as T. pose proof (OGPE_R _ R).
 pose proof (psiE0_R _ R S1) as U.
 pose proof (L_A _ R). pose proof (A_big _ R). pose proof (n_A _ R).
 unfold billM,lin3e212_merge.debit. fold q. replace (PEof q) with (2*S q+2)%nat by (unfold PEof;lia).
 rewrite U. unfold x. rewrite p4_eq. lia.
Qed.
