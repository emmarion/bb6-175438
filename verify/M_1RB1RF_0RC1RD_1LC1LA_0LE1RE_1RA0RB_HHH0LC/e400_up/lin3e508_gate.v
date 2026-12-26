From Coq Require Import Arith List Lia NArith ZArith Bool.
From L3 Require Import lin3e35_kap lin3e508_land lin3e492_quick lin3e502_date lin3e506_merge lin3e506_follow lin3e506_cycle lin3e506_move lin3e506_pre lin3e506_prefix.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem uniform_trail ka i t :
 20<=ka -> 2*(2+t)+8<=i<=12*ka -> 3*(2+t)<=i -> lowerTrail ka i t.
Proof. intros K L U j J. apply uniform_lower;lia. Qed.
Definition mergeChecks ka Q :=
 let i:=36+8*Q in let j:=9+2*Q in
 lowerMerge ka (i+2) (S j) /\ lowerMerge ka (i+6) (S (S j)).
Definition childCheck ka Q :=
 exists d, 2*S (ka+d)<=P0K ka /\ next_test_at ka (36+8*Q) (9+2*Q) d=true.
Lemma gate_iff ka Q :
 20<=ka -> Q<first_date ka ->
 (lowGate ka Q <-> mergeChecks ka Q /\ childCheck ka Q).
Proof.
 intros K B. unfold first_date in B.
 assert (D:8*Q<ka-12) by (apply Nat.mul_lt_mono_pos_l with (p:=8) in B;[pose proof (Nat.mul_div_le (ka-12) 8 ltac:(lia));lia|lia]).
 unfold lowGate,stripeGate,lowerCycle,lowerPair,mergeChecks,childCheck. cbv zeta.
 replace (20+8*Q+8+8) with (36+8*Q) by lia.
 replace (2+S (S (S (S (3+2*Q))))) with (9+2*Q) by lia.
 split.
 - intros (_ & ((_ & X) & _ & _ & Y) & H). exact (conj (conj X Y) H).
 - intros [[X Y] H]. split;[apply uniform_trail;lia|]. split;[|exact H].
   split;[split;[apply uniform_trail;lia|exact X]|].
   split;[apply uniform_trail;lia|]. split;[apply uniform_trail;lia|exact Y].
Qed.
Theorem lower_iff_checks ka :
 20<=ka ->
 (lowerChecks ka <-> forall Q, Q<first_date ka -> mergeChecks ka Q /\ childCheck ka Q).
Proof.
 intro K. unfold lowerChecks. split;intros A Q D;apply (gate_iff ka Q K D);apply A;exact D.
Qed.
