From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
Import ListNotations.
From L3 Require Import lin3e17_law lin3e38_lvk lin3e213_train lin3e361_train lin3e92_inv lin3e480_prices lin3e134_tok lin3e484_both lin3e219_cost lin3e484_place lin3e115_entry lin3e485_same lin3e364_value lin3e485_clock lin3e220_merge lin3e363_lower lin3e363_upper lin3e220_choice lin3e222_guard lin3e214_end lin3e20_zone lin3e487_gap lin3e38_sz lin3e365_tight lin3e213_pair lin3e104_cst lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma falls_all ka : (6<=ka)%nat -> short_space (PK ka) (gap_at_six ka) ->
 100*p4 (PK ka)<=signedM ka 10 3 (reserve10 ka) /\ 0<childTest ka 10 3 (reserve10 ka).
Proof.
 intros K S1. assert (H:(3<=ka)%nat) by lia. set (q:=PK ka) in *.
 set (g:=gap_at_six ka) in *.
 pose proof (charge_floor ka 10 H) as T. fold q in T.
 pose proof (price_positive ka K) as P.
 pose proof (return_upper q g S1) as U.
 pose proof (lin3e38_lvk.p4_lin q ltac:(destruct S1;lia)) as X. rewrite <-p4_eq in X.
 pose proof (gap_jump ka K) as D. fold g q in D.
 pose proof (Z.mul_le_mono_nonneg_l _ _ (1920*p4 q) ltac:(lia) D) as M.
 rewrite Z.mul_add_distr_l in M.
 pose proof (Z.mul_le_mono_nonneg_l _ _ (1920*p4 q) ltac:(lia)
   (ltac:(lia):10<=remT ka 10 3)) as L0.
 pose proof (Z.mul_nonneg_nonneg (p4 q) (p4 q) ltac:(lia) ltac:(lia)) as N.
 assert (Y:100*p4 q<=signedM ka 10 3 (reserve10 ka)).
 { unfold signedM. rewrite reserve_formula by lia. fold g q. pose proof (proj1 (proj2 S1)). lia. }
 split;[exact Y|]. rewrite child_short in Y by exact H. fold q in Y. destruct S1. lia.
Qed.
Lemma reserve_floor ka : (6<=ka)%nat -> short_space (PK ka) (gap_at_six ka) ->
 p4 (sizeM ka)+4<=Z.of_nat (reserve10 ka).
Proof.
 intros A P. assert (H:(3<=ka)%nat) by lia. set (q:=PK ka) in *. set (g:=gap_at_six ka) in *.
 pose proof (train_ledger q g ltac:(destruct P;lia) (kap_K ka H)) as T.
 cbv zeta in T. pose proof (short_value _ _ P) as (_ & _ & _ & U).
 assert (K:charge_at ka 8<=44*p4 q).
 { pose proof (proj2 (rem_amount ka 8 A ltac:(lia))) as [R _].
   pose proof (kr_max ka H). pose proof (lin3e17_law.LpN_Z (PK ka)) as Y0.
   rewrite <-p4_eq,fourS in Y0. unfold charge_at,q. lia. }
 pose proof (A_big _ (proj1 (szPL ka 0 H))) as B. change (1000000<=4^Z.of_nat q) in B.
 rewrite <-p4_eq in B. rewrite fourS in U.
 assert (Y:p4 (sizeM ka)=256*p4 q*p4 q).
 { replace (sizeM ka) with (4+(q+q))%nat by (unfold q,sizeM,PEof;lia).
   rewrite !p4plus. change (p4 4) with 256. ring. }
 
 Local Opaque L3.lin3e83_law.p2 L3.lin3e83_law.uK L3.lin3e83_law.Yq L3.lin3e83_law.cqK L3.lin3e83_law.pK L3.lin3b1_jump.LpN L3.lin3e93_sweep.p4 L3.lin3e35_kap.PK Z.pow L3.lin3e92_inv.remT.
 set (x:=p4 q) in *.
 pose proof (Z.mul_le_mono_nonneg_l _ _ x ltac:(lia) U) as M.
 pose proof (Z.mul_le_mono_nonneg_l _ _ x ltac:(lia) B) as L.
 rewrite reserve_formula by lia. fold q g. ring_simplify in M. ring_simplify in T. ring_simplify in Y. clear - Y K B M L T. lia.
Qed.
Local Transparent L3.lin3e83_law.p2 L3.lin3e83_law.uK L3.lin3e83_law.Yq L3.lin3e83_law.cqK L3.lin3e83_law.pK L3.lin3b1_jump.LpN L3.lin3e93_sweep.p4 L3.lin3e35_kap.PK Z.pow L3.lin3e92_inv.remT.
Lemma test_bound ka : (6<=ka)%nat -> short_space (PK ka) (gap_at_six ka) ->
 4*childTest ka 10 3 (reserve10 ka)<=p4 (sizeM ka).
Proof.
 intros K P. assert (H:(3<=ka)%nat) by lia.
 pose proof (proj2 (early_price ka 10 3 K ltac:(lia) ltac:(lia) ltac:(unfold expZ;lia))) as R.
 unfold bandR in R. apply Z.leb_le in R.
 pose proof (reserve_floor ka K P) as F.
 pose proof (tight_ceiling (PK ka) (szPL ka 0 H) (remT ka 10 3)
   ltac:(destruct P;lia) ltac:(lia)) as B.
 change (4*billM ka 10 3<5*4^Z.of_nat (sizeM ka)) in B.
 rewrite <-p4_eq in B.
 pose proof (child_short ka 10 3 (reserve10 ka) H) as Y.
 unfold signedM in Y. lia.
Qed.
