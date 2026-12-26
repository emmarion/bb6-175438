From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
Import ListNotations.
From L3 Require Import lin3e213_train lin3e214_end lin3e20_zone lin3e115_entry lin3e92_inv lin3e361_train lin3e362_count lin3e362_room lin3e362_gate lin3e220_front lin3e220_merge lin3e222_guard lin3e213_pair lin3e220_choice lin3e365_tight lin3e364_value lin3e104_cst lin3e38_sz lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma kept_floor ka a g : (3<=ka)%nat -> can_enter ka a -> short_space (PK ka) g ->
 p4 (sizeM ka)+4<=Z.of_nat (rear10 ka a g).
Proof.
 intros H C P. set (q:=PK ka) in *.
 pose proof (train_ledger q g ltac:(destruct P;lia) (kap_K ka H)) as T.
 cbv zeta in T. pose proof (short_value _ _ P) as (_ & _ & _ & U).
 pose proof (price_bound _ _ H C) as K. fold q in K.
 pose proof (A_big _ (proj1 (szPL ka 0 H))) as B. change (1000000<=4^Z.of_nat q) in B.
 rewrite <-p4_eq in B. rewrite fourS in U.
 assert (Y:p4 (sizeM ka)=256*p4 q*p4 q).
 { replace (sizeM ka) with (4+(q+q))%nat by (unfold q,sizeM,PEof;lia).
   rewrite !p4plus. change (p4 4) with 256. ring. }
 set (x:=p4 q) in *.
 pose proof (Z.mul_le_mono_nonneg_l _ _ x ltac:(lia) U) as M.
 pose proof (Z.mul_le_mono_nonneg_l _ _ x ltac:(lia) B) as L.
 unfold rear10. fold q. ring_simplify in M. ring_simplify in T. ring_simplify in Y. clear - Y K B M L T. lia.
Qed.
Theorem adjusted_bound ka a g : (3<=ka)%nat -> can_enter ka a -> permit3 ka (i8K ka a) ->
 short_space (PK ka) g ->
 4*childTest ka (i8K ka a) 3 (rear10 ka a g)<=p4 (sizeM ka).
Proof.
 intros H C (_ & _ & R) P. unfold bandR in R. apply Z.leb_le in R.
 pose proof (kept_floor _ _ _ H C P) as F.
 pose proof (tight_ceiling (PK ka) (szPL ka 0 H) (remT ka (i8K ka a) 3)
   ltac:(destruct P;lia) ltac:(lia)) as B.
 change (4*billM ka (i8K ka a) 3<5*4^Z.of_nat (sizeM ka)) in B.
 rewrite <-p4_eq in B.
 pose proof (child_short ka (i8K ka a) 3 (rear10 ka a g) H) as Y.
 unfold signedM in Y. lia.
Qed.
