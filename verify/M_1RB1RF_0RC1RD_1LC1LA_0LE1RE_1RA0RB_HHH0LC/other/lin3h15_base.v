From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e9_inv lin3e38_k2 lin3e227_relay lin3e224_class lin3e495_class lin3e259_block lin3e368_origin lin3e374_dates lin3h05_origin.
Class Line := irr : bool.
Section Line.
Context {L : Line}.
Definition lineOg : nat := origin irr.
Lemma origin_range : lineOg<=1 /\ origin irr=lineOg.
Proof. unfold lineOg,origin. destruct irr; split; (lia||reflexivity). Qed.
End Line.
Section Pair.
Context {L : Line}.
Lemma dated_indices Q :
 indexB irr 2 Q=12+8*S Q-3*lineOg /\ waitB irr 2 Q=1+2*S Q-lineOg.
Proof. unfold lineOg,indexB,waitB,origin,indexAt,waitingAt,pairsAt. destruct irr; lia. Qed.
End Pair.
Section Class.
Context {L : Line}.
Definition first_date ka := first_dateO irr ka.
Lemma correct_date ka Q : first_date ka<=Q <-> ka+2*lineOg<=19+8*Q \/ ka<=12 /\ 2*lineOg<8*S Q.
Proof. apply correct_dateO. Qed.
Theorem class_date ka Q : 6<=ka ->
 ((remB ka irr 2 Q mod mZ (ka+5)=c2K ka)%Z <-> first_date ka<=Q).
Proof.
 intro K. unfold remB,balanceAt. rewrite upper_class_exact.
 - rewrite correct_date. unfold largeExp. rewrite (proj1 (dated_indices Q)),(proj2 (dated_indices Q)).
   pose proof origin_range. lia.
 - lia.
 - unfold shift_exp. rewrite (proj1 (dated_indices Q)),(proj2 (dated_indices Q)). pose proof origin_range. lia.
Qed.
End Class.
Section Mature.
Context {L : Line}.
Definition matureLine ka := irr=false \/ ka<=17.
Lemma mature_first ka : matureLine ka -> ka<20 -> first_date ka=0.
Proof.
 unfold matureLine,first_date,first_dateO,origin. intros M K. apply Nat.div_small.
 destruct irr;[destruct M as [M|M];[discriminate|lia]|lia].
Qed.
End Mature.
Lemma regular_case {L : Line} (P : Line -> Prop) : irr=false -> P false -> P L.
Proof. unfold irr. intros ->. exact (fun H=>H). Qed.
