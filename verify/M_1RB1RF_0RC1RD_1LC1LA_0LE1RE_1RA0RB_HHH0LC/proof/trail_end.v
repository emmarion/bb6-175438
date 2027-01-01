(* Where a pass over a trail ends, and how many turns are left there. *)
From L3 Require pair_first pair_three list_read token_formula token_tests token_window pair_turn pair_last_scale.
From L3 Require Import size_regular register_size.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require trail_turn size_level.
Import size_regular list_read size_level trail_turn pair_first pair_three token_formula token_window token_tests pair_turn.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
(* The end of a pass over m, on a regular (o=false) or line opening. *)
Definition leftCountO (o:bool) m := if Nat.even (cntA m o) then 2 else 1.
Definition tailSeedO o m := if Nat.even m then 2*leftCountO o m else 2*leftCountO o m-1.
Definition turnsLeftO o m h := (cntA m o-2*h-leftCountO o m)/2.
(* The head of the pair i dies at the count m: the token m+2 of the next pair still pays, and the token m+3 does not. *)
Definition diesAt k i m := (tokJ k (i+2) (m+3)<capK k<=tokJ k (i+2) (m+2))%Z.
Lemma refused_token k i t :
 3<=k -> expOK i (2+t) -> (2^pK k<=1280*Yq k i (2+t))%Z -> (tokJ k (i+2) (t+2)<capK k)%Z.
Proof.
 intros K E P. apply Z.nle_gt. intro C. apply (cross_Y k K (i+2) (t+2) ltac:(unfold expZ,expOK in *;lia)) in C.
 rewrite (Nat.add_comm t 2),(Yq_shift k i (2+t) E) in C. lia.
Qed.
Lemma one_crossing k i m n : 3<=k -> 2*m<=i -> 2*n<=i -> diesAt k i m -> diesAt k i n -> m=n.
Proof.
 intro K. assert (H:forall m n,2*n<=i -> diesAt k i m -> diesAt k i n -> n<=m).
 { intros a b I (X & _) (_ & Y). apply Nat.nlt_ge. intro L. pose proof (tokJ_anti k (i+2) (a+3) (b+2) K ltac:(lia) ltac:(lia) ltac:(lia)). lia. }
 intros I J X Y. apply Nat.le_antisymm;apply H;assumption.
Qed.
(* If a token is refused, the head dies before it. Some token always pays: it does at a later pair, and tokens fall from pair to pair. *)
Lemma head_dies k i v b t : 3<=k -> 2<=i -> 1<=b -> 2*b<=i+2*v -> diesAt k (i+2*v) b ->
 2*t<=i -> (tokJ k (i+2) (t+2)<capK k)%Z -> exists m,1<=m<t /\ diesAt k i m.
Proof.
 intros K I B V (_ & End) T L.
 assert (First:(capK k<=tokJ k (i+2) 3)%Z).
 { pose proof (tokJ_anti k (i+2*v+2) 3 (b+2) K ltac:(lia) ltac:(lia) ltac:(lia)) as A. pose proof (Z.le_trans _ _ _ End A) as C. clear End A V T L.
   induction v as [|v IH];[rewrite Nat.add_0_r in C;exact C|]. apply IH.
   pose proof (proj1 (rem_next k (i+2*v+2) 3 K ltac:(clear;lia) ltac:(clear - I;lia))) as R. replace (i+2*v+2+2) with (i+2*S v+2) in R by (clear;lia). unfold tokJ in *. clear - C R. lia. }
 clear v V End. induction t as [|t IH].
 - pose proof (tokJ_anti k (i+2) 2 3 K ltac:(lia) ltac:(lia) ltac:(lia)). cbn [Nat.add] in L. lia.
 - destruct (Z.lt_ge_cases (tokJ k (i+2) (t+2)) (capK k)) as [N|N].
   + destruct (IH ltac:(lia) N) as (m & M & X). exists m. split;[lia|exact X].
   + exists t. split;[|split;[replace (t+3) with (S t+2) by lia;exact L|exact N]]. destruct t;[cbn [Nat.add] in *|];lia.
Qed.
(* A pair costs 256 times the one before, and a token less than four times the one before. So the next head dies more than three tokens earlier. *)
Lemma sooner k i m : 3<=k -> 1<=m -> 2*m+2<=i -> diesAt k i m -> (tokJ k (i+2+2) (m-1+2)<capK k)%Z.
Proof.
 intros K M I (X & _). apply (refused_token k (i+2) (m-1) K ltac:(unfold expOK;lia)).
 apply Z.nlt_ge. intro L. apply (Z.lt_irrefl (capK k)). refine (Z.le_lt_trans _ _ _ _ X). apply (cross_Y k K (i+2) (m+3) ltac:(unfold expZ;lia)).
 pose proof (Yq_step k (i+2) (2+(m-1)) ltac:(lia) ltac:(lia)) as A. pose proof (Yq_step k (i+2) (S (2+(m-1))) ltac:(lia) ltac:(lia)) as B.
 replace (m+3) with (S (S (2+(m-1)))) by lia. pose proof (Yq_low k (i+2) (2+(m-1)) ltac:(lia)). lia.
Qed.
(* The last pairs, with l pairs behind them: one exact price for each parity of the level. *)
Lemma last_mark m l :
 let k:=S m+2 in let i:=listEnd k-(l+1) in let a:=if Nat.even m then 2*l else 2*l-1 in
 1<=l<=2 -> expOK i (a+2) /\ (tokJ k i (a+3)<capK k<=tokJ k i (a+2))%Z.
Proof.
 intros k i a L. assert (K:3<=k) by (unfold k;lia). pose proof (list_long k K) as N. assert (A:1<=a<=4) by (unfold a;destruct (Nat.even m);lia).
 split;[unfold expOK,i;lia|].
 set (c:=(4*Z.of_nat l+(if Nat.even m then 19 else 17)+8*Z.of_nat a)%Z). set (e:=(4*Z.of_nat i-6-8*Z.of_nat a)%Z).
 assert (E:pK k=(e+(2*Z.of_nat k+c))%Z).
 { pose proof (list_length false m) as H. rewrite list_count in H. fold k in H. unfold e,c,i. destruct (Nat.even m);lia. }
 assert (E0:(0<=e /\ 0<=c)%Z) by (unfold e,c,i;destruct (Nat.even m);lia). assert (U:(64<=p4 k)%Z) by exact (compare_p4 3 k K).
 assert (Limit:(2^pK k=2^e*(p4 k*2^c))%Z) by (rewrite p4_eq,E,!Z.pow_add_r,Z.pow_mul_r by lia;reflexivity).
 assert (Price:(Yq k i (a+2)=2^e*(1479*(87+30*p4 k)*1021^Z.of_nat a))%Z) by (unfold Yq,cqK;replace (a+2-2) with a by lia;fold e;ring).
 assert (Q:(5*(1479*(87+30*p4 k)*1021^Z.of_nat a)<p4 k*2^c /\ 256*(p4 k*2^c)<=1021*(5*(1479*(87+30*p4 k)*1021^Z.of_nat a)))%Z).
 { clear - U L. unfold c,a. generalize dependent (p4 k). intros u U. assert (Two:l=1 \/ l=2) by lia.
   destruct Two as [-> | ->];destruct (Nat.even m);cbn - [Z.mul Z.pow Z.add];lia. }
 pose proof (Z.pow_pos_nonneg 2 e ltac:(lia) (proj1 E0)) as P. pose proof (Yq_step k i (a+2) ltac:(lia) ltac:(unfold i;lia)) as J.
 set (w:=(1479*(87+30*p4 k)*1021^Z.of_nat a)%Z) in *. set (h:=(p4 k*2^c)%Z) in *. replace (a+3) with (S (a+2)) by lia.
 destruct Q as (Q1 & Q2). apply (Z.mul_lt_mono_pos_l _ _ _ P) in Q1. apply (Z.mul_le_mono_pos_l _ _ _ P) in Q2.
 split;[apply Z.nle_gt;intro C;apply (cross_Y k K i (S (a+2)) ltac:(unfold expZ,i;lia)) in C|apply (cross_Y k K i (a+2) ltac:(unfold expZ,i;lia))];
  rewrite Limit in *;rewrite Price in *;lia.
Qed.
Lemma turns_specO o m h : 2*h+4<=cntA m o ->
 let u:=turnsLeftO o m h in 1<=u /\ cntA m o=2*h+2*u+leftCountO o m.
Proof.
 intros H u. unfold u,turnsLeftO,leftCountO.
 destruct (Nat.even (cntA m o)) eqn:E;[apply Nat.even_spec in E|rewrite <-Nat.negb_odd in E;apply Bool.negb_false_iff,Nat.odd_spec in E];destruct E as [a Ea];
  match goal with |- context[?x/2] => pose proof (Nat.div_mod_eq x 2);pose proof (Nat.mod_upper_bound x 2 ltac:(lia)) end;lia.
Qed.
(* Moving the head forward by d pairs consumes exactly d turns. *)
Lemma turns_gap o m h k d : h+d=k -> 2*k+4<=cntA m o ->
 turnsLeftO o m h=turnsLeftO o m k+d.
Proof.
 intros E N. destruct (turns_specO o m h ltac:(lia)) as (_ & A).
 destruct (turns_specO o m k N) as (_ & B). lia.
Qed.
Definition trailEnd o m := cntA m o+origin o-leftCountO o m.
(* A pass through the trail ends at the same place from every pair. X is what it leaves there. *)
Definition tailAt o m l X dst :=
 TrS (S m+2) (trailEnd o m) (tailSeedO o m+1) (L6K (S m+2)) X (leftFrom (S m+2) (trailEnd o m) l) dst.
