From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_lvl lin3e39_inst.
Import ListNotations.
From L3 Require Import lin3e302_rise lin3e27_geo lin3e40_w4 lin3e303_number lin3e304_drift lin3e304_many lin3e304_scan lin3e304_prefix.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma cutoff (P:nat->Prop) bound :
 (forall j,P j \/ ~P j) -> (forall j k,j<=k -> P k -> P j) ->
 ~P (S bound) -> exists h,forall j,0<j -> (P j <-> j<=h).
Proof.
 intros D L. induction bound as [|b IH];intro H.
 - exists 0. intros j J. split;[intro K;exfalso;apply H;eapply L;[|exact K];lia|lia].
 - destruct (D (S b)) as [Y|N].
   + exists (S b). intros j J. split.
     * intro K. destruct (le_dec j (S b));[assumption|].
       exfalso. apply H. eapply L;[|exact K];lia.
     * intro K. exact (L j (S b) K Y).
   + exact (IH N).
Qed.
Local Opaque lamT upward threshold marks.
Lemma test_dec ka A b i n J V :
 row_check ka A b i n J V \/ ~row_check ka A b i n J V.
Proof. unfold row_check,drift. destruct (Z_lt_dec (muL (lamT i)^Z.of_nat (marks A b i n)*lamNext (lamT i)^Z.of_nat (J*4^n)*V) (lamT i^Z.of_nat (S (marks A b i n))*threshold ka i));auto. Qed.
Lemma scan_dec ka A b J i n V : scan ka A b J i n V \/ ~scan ka A b J i n V.
Proof.
 revert i V. induction n as [|n IH];intros i V;cbn [scan].
 - apply test_dec.
 - assert (R:row_check ka A b i (S n) J V \/ ~row_check ka A b i (S n) J V)
     by apply test_dec.
   destruct R as [H|H];[|right;intros [U _];contradiction].
   destruct (IH (S i) (upward (PL ka (S i)) (lamT i) (marks A b i (S n)) V)) as [Y|Y].
   + left;exact (conj H Y).
   + right;intros [_ T];contradiction.
Qed.
Theorem scan_cutoff ka A b i n V :
 (0<V)%Z -> exists h,forall J,0<J -> (scan ka A b J i n V <-> J<=h).
Proof.
 intro H. set (U:=(lamT i^Z.of_nat (S (marks A b i n))*threshold ka i)%Z).
 apply (cutoff (fun j=>scan ka A b j i n V) (Z.to_nat U)).
 - intro j. apply scan_dec.
 - intros j k L. apply scan_prefix;[lia|exact L].
 - intro T.
   assert (F:row_check ka A b i n (S (Z.to_nat U)) V).
   { destruct n;[exact T|exact (proj1 T)]. }
   pose proof (drift_finite _ _ _ _ _ (lamT_ge i) H F) as D.
   change (Z.of_nat (S (Z.to_nat U)*4^n)<U)%Z in D.
   assert (L:S (Z.to_nat U)<=S (Z.to_nat U)*4^n).
   { pose proof (Nat.pow_nonzero 4 n ltac:(lia)). nia. }
   lia.
Qed.
