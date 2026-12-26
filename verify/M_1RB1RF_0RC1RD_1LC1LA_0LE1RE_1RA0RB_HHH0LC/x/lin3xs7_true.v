From L3 Require lin3e668_law lin3e671_law lin3e83_law lin3e765_back lin3e584_plan lin3e584_row lin3e653_find lin3e653_start lin3e653_site lin3e565_tail lin3i04_ten lin3w11_rows lin3w48_c_w11_tests lin3w48_c_w12_level lin3w48_c_w17_rest lin3w48_c_w17_step lin3w48_c_w18_low lin3w48_c_w24_two lin3w48_c_w36_test lin3w54_wlevel.
From Coq Require Import Arith List ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e699_guard lin3w48_fast lin3y03_num lin3y03_level.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Local Notation pK := lin3e83_law.pK.
Local Notation thirdLength := lin3e565_tail.thirdLength.
Local Notation limitAt := lin3e653_find.limitAt.
(* lin3xs7_true: THE MACHINE'S OWN TABLE.  Every number a regular / child table may carry is a definition on the machine's side already, total in the level k:
   lastTurn k, rootDate k and the row dates rowN k i (i = 0 is row two).  own_numbers: a table that passes the common part of the checkers carries exactly these numbers
   (every row kind), so a table is a function of k and of three labels.  own_common: that table then passes the common part itself. *)
Definition rowN (k i:nat) : nat := match i with
 | 0 => lin3e653_start.horizonX k | 1 => lin3e653_start.horizonY k | 2 => lin3e653_site.fourthAge k
 | S (S (S j)) => limitAt (lin3e584_row.profile k (S j)) (lin3e584_plan.amount k (S j)) (lin3e765_back.indexAge k j) end.
(* THE RECURSION IN i: row i+1 is cut off at the first date over its price, or at the deadline set by row i *)
Definition rowDeck (k i:nat) := match i with
 | 0 => (lin3e437_six.secondD k,lin3e554_source.initialUpper k) | 1 => (lin3e41_fin.d4K k 0 0 0,lin3e566_law.thirdValue k 0)
 | S (S j) => (lin3e584_row.profile k j,lin3e584_plan.amount k j) end.
Theorem row_step k i : rowN k (S i)=limitAt (fst (rowDeck k (S i))) (snd (rowDeck k (S i))) (thirdLength (rowN k i)).
Proof.
 destruct i as [|[|[|j]]];cbn [rowN rowDeck fst snd].
 - unfold lin3e653_start.horizonY. reflexivity.
 - unfold lin3e653_site.fourthAge. reflexivity.
 - unfold lin3e765_back.indexAge. cbn [lin3e764_clock.ordinary fst]. reflexivity.
 - rewrite lin3i04_ten.index_step. reflexivity.
Qed.
Theorem row_deadline k i : rowN k (S i)<=thirdLength (rowN k i).
Proof. rewrite row_step. exact (proj1 (lin3e653_find.limit_spec _ _ _)). Qed.
(* below its date a row is under its limit; a row that stops before its deadline is over it: true for every k and i *)
Theorem row_before k i h : h<rowN k (S i) -> (lin3e570_row.rowPrice (fst (rowDeck k (S i))) (snd (rowDeck k (S i))) h<=lin3e41_tow.dM (fst (rowDeck k (S i))))%Z.
Proof. rewrite row_step. exact (proj2 (proj2 (lin3e653_find.limit_spec _ _ _)) h). Qed.
Theorem row_tie_or_over k i : rowN k (S i)=thirdLength (rowN k i) \/ (lin3e41_tow.dM (fst (rowDeck k (S i)))<lin3e570_row.rowPrice (fst (rowDeck k (S i))) (snd (rowDeck k (S i))) (rowN k (S i)))%Z.
Proof. rewrite row_step. exact (proj1 (proj2 (lin3e653_find.limit_spec _ _ _))). Qed.
Definition datesOf (k:nat) : list Z := List.map (fun i=>Z.of_nat (rowN k i)) (seq 0 (k-4)).
Definition trueT (s:stopKind) (o:rootKind) (w:rowKind) (k:nat) : RegLevel := Build_RegLevel s o w (Z.of_nat (lastTurn k)) (Z.of_nat (rootDate k)) (datesOf k).
Definition ownRows (k z:nat) (r:RegLevel) : Prop :=
 row 0 r=Z.of_nat (rowN k 0) /\ row 1 r=Z.of_nat (rowN k 1) /\ row 2 r=Z.of_nat (rowN k 2) /\ forall i,i<z -> nth i (above z r) 0%Z=Z.of_nat (rowN k (3+i)) /\ 9<=rowN k (3+i).
Lemma cut_second k U2 F X : 7<=k -> pK k=X -> Z.of_nat (finalK k)=F -> lin3w48_c_w12_level.cutT k 0 U2 (F+1)%Z X=true -> Z.of_nat (lin3e653_start.horizonX k)=U2.
Proof.
 intros K EX EF P. pose proof (lin3w48_c_w12_level.cutT_low _ _ _ _ _ P) as Lo.
 destruct (lin3w48_c_w12_level.cut_facts k 0 (Z.to_nat U2) (S (finalK k)) U2 (F+1)%Z X K EX ltac:(clear - Lo;lia) ltac:(clear - EF;lia) P) as (h & Eh & S0 & H1 & _).
 destruct (lin3w11_rows.second_cut k h K S0 H1) as (Eu & _). rewrite <-Eh in Eu. rewrite Eu. clear - Lo. lia.
Qed.
Theorem own_rows n0 z r : let k:=level (S n0) in commonT n0 z r=true -> ownRows k z r.
Proof.
 intros k T. destruct (reg_parts n0 z r T) as ((Kz & Z1 & Zb) & _ & P & _ & _ & EX & EF & Rw & _). fold k in Kz,P,EX,EF,Rw.
 assert (K:7<=k) by (clear - Kz;lia). unfold rowsP in Rw. fold k in Rw. unfold ownRows. cbn [rowN Nat.add]. destruct (gW r).
 - pose proof (lin3w48_c_w12_level.row2 _ _ _ _ _ _ _ _ K Kz EX EF Rw) as (A & _). pose proof (lin3w48_c_w12_level.row3 _ _ _ _ _ _ _ _ K Kz EX EF Rw) as (B & _).
   pose proof (lin3w48_c_w12_level.row4 _ _ _ _ _ _ _ _ K Kz EX EF Rw) as (D & _). split;[symmetry;exact A|]. split;[symmetry;exact B|]. split;[symmetry;exact D|]. intros i Hi.
   destruct (lin3w48_c_w12_level.row_up _ _ _ _ _ _ _ _ K Kz EX Rw i Hi (lin3w48_c_w12_level.ages _ _ _ _ _ _ _ _ K Kz EX EF Rw i Hi)) as (G & N & _). split;[symmetry;exact G|exact N].
 - destruct Rw as (R1 & R2 & _). pose proof (proj1 (lin3w48_c_w24_two.paid_facts _ _ _ _ K EX EF R1)) as A.
   pose proof (lin3w48_c_w17_rest.row3 _ _ _ _ _ _ _ K Kz EX A R2) as (B & _). pose proof (lin3w48_c_w17_rest.row4 _ _ _ _ _ _ _ K Kz EX A R2) as (D & _).
   split;[symmetry;exact A|]. split;[symmetry;exact B|]. split;[symmetry;exact D|]. intros i Hi.
   destruct (lin3w48_c_w17_rest.row_up _ _ _ _ _ _ _ K Kz EX R2 i Hi (lin3w48_c_w17_rest.ages _ _ _ _ _ _ _ K Kz EX A R2 i Hi)) as (G & N & _). split;[symmetry;exact G|exact N].
 - destruct Rw as (R1 & R2). pose proof (proj1 (lin3w48_c_w18_low.odd_facts _ _ _ _ K EX EF R1)) as A.
   pose proof (lin3w48_c_w17_rest.row3 _ _ _ _ _ _ _ K Kz EX A R2) as (B & _). pose proof (lin3w48_c_w17_rest.row4 _ _ _ _ _ _ _ K Kz EX A R2) as (D & _).
   split;[symmetry;exact A|]. split;[symmetry;exact B|]. split;[symmetry;exact D|]. intros i Hi.
   destruct (lin3w48_c_w17_rest.row_up _ _ _ _ _ _ _ K Kz EX R2 i Hi (lin3w48_c_w17_rest.ages _ _ _ _ _ _ _ K Kz EX A R2 i Hi)) as (G & N & _). split;[symmetry;exact G|exact N].
 - destruct Rw as (R1 & R2). pose proof (proj1 (lin3w48_c_w17_step.low_facts _ _ _ _ K EX EF R1)) as A.
   pose proof (lin3w48_c_w17_rest.row3 _ _ _ _ _ _ _ K Kz EX A R2) as (B & _). pose proof (lin3w48_c_w17_rest.row4 _ _ _ _ _ _ _ K Kz EX A R2) as (D & _).
   split;[symmetry;exact A|]. split;[symmetry;exact B|]. split;[symmetry;exact D|]. intros i Hi.
   destruct (lin3w48_c_w17_rest.row_up _ _ _ _ _ _ _ K Kz EX R2 i Hi (lin3w48_c_w17_rest.ages _ _ _ _ _ _ _ K Kz EX A R2 i Hi)) as (G & N & _). split;[symmetry;exact G|exact N].
 - pose proof (lin3w54_wlevel.row2E _ _ _ _ _ _ _ _ K Kz EX EF Rw) as (A & _). pose proof (lin3w54_wlevel.row3E _ _ _ _ _ _ _ _ K Kz EX EF Rw) as (B & _).
   pose proof (lin3w54_wlevel.row4E _ _ _ _ _ _ _ _ K Kz EX EF Rw) as (D & _). split;[symmetry;exact A|]. split;[symmetry;exact B|]. split;[symmetry;exact D|]. intros i Hi.
   destruct (lin3w54_wlevel.row_upE _ _ _ _ _ _ _ _ K Kz EX Rw i Hi (lin3w54_wlevel.agesE _ _ _ _ _ _ _ _ K Kz EX EF Rw i Hi)) as (G & N & _). split;[symmetry;exact G|exact N].
 - destruct Rw as (R1 & R2). pose proof (cut_second _ _ _ _ K EX EF R1) as A.
   pose proof (lin3w48_c_w36_test.row3 _ _ _ _ _ _ _ K Kz EX A R2) as (B & _). pose proof (lin3w48_c_w36_test.row4 _ _ _ _ _ _ _ K Kz EX A R2) as (D & _).
   split;[symmetry;exact A|]. split;[symmetry;exact B|]. split;[symmetry;exact D|]. intros i Hi.
   destruct (lin3w48_c_w36_test.row_up _ _ _ _ _ _ _ K Kz EX R2 i Hi (lin3w48_c_w36_test.ages _ _ _ _ _ _ _ K Kz EX A R2 i Hi)) as (G & N & _). split;[symmetry;exact G|exact N].
Qed.
Theorem own_numbers n0 z r : let k:=level (S n0) in commonT n0 z r=true -> gQ r=Z.of_nat (lastTurn k) /\ gC r=Z.of_nat (rootDate k) /\ ownRows k z r.
Proof.
 intros k T. destruct (reg_parts n0 z r T) as (_ & (V & VQ & _) & _). split;[symmetry;exact VQ|]. split;[symmetry;exact V|exact (own_rows n0 z r T)].
Qed.
(* two accepted tables of one level agree in every number, whatever their labels *)
Theorem numbers_unique n0 z r r' : commonT n0 z r=true -> commonT n0 z r'=true ->
 gQ r=gQ r' /\ gC r=gC r' /\ row 0 r=row 0 r' /\ row 1 r=row 1 r' /\ row 2 r=row 2 r' /\ forall i,i<z -> nth i (above z r) 0%Z=nth i (above z r') 0%Z.
Proof.
 intros A B. destruct (own_numbers n0 z r A) as (-> & -> & -> & -> & -> & R). destruct (own_numbers n0 z r' B) as (-> & -> & -> & -> & -> & R').
 repeat (split;[reflexivity|]). intros i Hi. rewrite (proj1 (R i Hi)),(proj1 (R' i Hi)). reflexivity.
Qed.
Lemma dates_len k : length (datesOf k)=k-4. Proof. unfold datesOf. rewrite map_length,seq_length. reflexivity. Qed.
Lemma dates_nth k i : i<k-4 -> nth i (datesOf k) 0%Z=Z.of_nat (rowN k i).
Proof.
 intro H. unfold datesOf. rewrite (nth_indep _ 0%Z (Z.of_nat (rowN k 0))) by (rewrite map_length,seq_length;exact H).
 rewrite (map_nth (fun i=>Z.of_nat (rowN k i))),seq_nth by exact H. reflexivity.
Qed.
Lemma ties_len n : forall U,length (tiesFrom n U)=n. Proof. induction n as [|n IH];intro U;[reflexivity|]. cbn [tiesFrom length]. rewrite IH. reflexivity. Qed.
Lemma skip_nth {A} (d:A) n : forall l i,nth i (skipn n l) d=nth (n+i) l d.
Proof. induction n as [|n IH];intros l i;[reflexivity|]. destruct l as [|a l];[destruct i;reflexivity|]. exact (IH l i). Qed.
Lemma own_above s o w k z : k=z+7 -> forall i,i<z -> nth i (above z (trueT s o w k)) 0%Z=Z.of_nat (rowN k (3+i)).
Proof.
 intros E i Hi. unfold above,trueT. cbn [gCut]. rewrite app_nth1 by (rewrite skipn_length,dates_len;clear - E Hi;lia).
 rewrite skip_nth. apply dates_nth. clear - E Hi. lia.
Qed.
Lemma above_len z r : length (gCut r)<=z+3 -> 3<=length (gCut r) -> length (above z r)=z.
Proof. intros A B. unfold above. rewrite app_length,ties_len,skipn_length. clear - A B. lia. Qed.
Lemma own_list n0 z r : let k:=level (S n0) in commonT n0 z r=true -> length (gCut r)<=z+3 -> above z r=above z (trueT (gS r) (gR r) (gW r) k).
Proof.
 intros k T L. pose proof (own_rows n0 z r T) as (_ & _ & _ & R). destruct (reg_parts n0 z r T) as ((Kz & Z1 & _) & _). fold k in R,Kz.
 assert (L3:3<=length (gCut r)). { unfold commonT in T. cbv zeta in T. do 3 (apply both in T;destruct T as (T & _)). unfold sizeT in T. apply both in T. destruct T as (T & _). apply both in T. exact (proj1 (Nat.leb_le _ _) (proj2 T)). }
 assert (M:length (above z (trueT (gS r) (gR r) (gW r) k))=z) by (apply above_len;unfold trueT;cbn [gCut];rewrite dates_len;clear - Kz Z1;lia).
 apply (nth_ext _ _ 0%Z 0%Z);[rewrite M;exact (above_len z r L L3)|]. rewrite (above_len z r L L3). intros i Hi. rewrite (proj1 (R i Hi)),(own_above _ _ _ k z Kz i Hi). reflexivity.
Qed.
(* the chain test holds for the machine's own dates as soon as they are at least 9: the order is by construction (row_deadline) *)
Lemma thirdLen_z a : 9<=a -> Z.of_nat (thirdLength a)=((Z.of_nat a-9)/4)%Z.
Proof. intro H. unfold lin3e565_tail.thirdLength. rewrite Nat2Z.inj_div. f_equal. clear - H. lia. Qed.
Lemma chain_own k n : forall i M,(Z.of_nat (rowN k i)<=M)%Z -> (forall j,i<=j<i+n -> 9<=rowN k j) -> chainT M (List.map (fun i=>Z.of_nat (rowN k i)) (seq i n))=true.
Proof.
 induction n as [|n IH];intros i M H B;[reflexivity|]. change (((9<=?Z.of_nat (rowN k i))%Z &&& (Z.of_nat (rowN k i)<=?M)%Z &&& chainT ((Z.of_nat (rowN k i)-9)/4)%Z (List.map (fun i=>Z.of_nat (rowN k i)) (seq (S i) n)))=true). pose proof (B i ltac:(clear;lia)) as N.
 assert (N9:(9<=?Z.of_nat (rowN k i))%Z=true) by (apply Z.leb_le;clear - N;lia). apply Z.leb_le in H. rewrite N9,H. apply IH.
 - rewrite <-(thirdLen_z _ N). apply Nat2Z.inj_le. apply row_deadline.
 - intros j J. apply B. clear - J. lia.
Qed.
Theorem own_common n0 z r : let k:=level (S n0) in commonT n0 z r=true -> length (gCut r)<=z+3 -> commonT n0 z (trueT (gS r) (gR r) (gW r) k)=true.
Proof.
 intros k T L. pose proof (own_list n0 z r T L) as Ab. pose proof (own_numbers n0 z r T) as (EQ & EC & R0 & R1 & R2 & Ru). fold k in Ab,EQ,EC,R0,R1,R2,Ru.
 destruct (reg_parts n0 z r T) as ((Kz & Z1 & _) & _). fold k in Kz.
 unfold commonT in T |- *. cbv zeta in T |- *. fold k in T |- *. apply both in T. destruct T as (T & Rw). apply both in T. destruct T as (T & Ro). apply both in T. destruct T as (Sz & St).
 set (r':=trueT (gS r) (gR r) (gW r) k) in *. change (gS r') with (gS r). change (gR r') with (gR r).
 assert (Q':gQ r'=gQ r) by (symmetry;exact EQ). assert (C':gC r'=gC r) by (symmetry;exact EC).
 assert (F':callZ r'=callZ r) by (unfold callZ;rewrite C';reflexivity).
 assert (r0:row 0 r'=row 0 r) by (rewrite R0;apply dates_nth;clear - Kz;lia).
 assert (r1:row 1 r'=row 1 r) by (rewrite R1;apply dates_nth;clear - Kz;lia).
 assert (r2:row 2 r'=row 2 r) by (rewrite R2;apply dates_nth;clear - Kz;lia).
 rewrite Q',C'. rewrite St,Ro.
 assert (Sz':sizeT k z r'=true).
 { unfold sizeT in Sz |- *. rewrite Q',C',F'. do 7 (apply both in Sz;let A:=fresh "A" in destruct Sz as (Sz & A)). rewrite Sz,A5,A4,A3,A2,A1. apply Nat.leb_le in A0.
   assert (L4:Nat.leb 3 (k-4)=true) by (apply Nat.leb_le;clear - Kz Z1;lia). change (gCut r') with (datesOf k). rewrite dates_len,L4.
   unfold row in R0,R1,R2. destruct (gCut r) as [|a [|b [|c l]]];try (exfalso;clear - A0;cbn [length] in A0;lia). cbn [nth] in R0,R1,R2. cbn [chainT] in A.
   do 2 (apply both in A;let B:=fresh "B" in destruct A as (A & B)). rename B into X1. apply both in X1. destruct X1 as (X1 & X2). apply both in X1. destruct X1 as (X0 & X1).
   apply both in X2. destruct X2 as (X2 & _). apply both in X2. destruct X2 as (X2 & _).
   apply Z.leb_le in A,B0,X0,X2. unfold datesOf. apply chain_own;[rewrite <-R0;exact B0|].
   intros j J. destruct j as [|[|[|j]]];[clear - A R0;lia|clear - X0 R1;lia|clear - X2 R2;lia|]. exact (proj2 (Ru j ltac:(clear - J Kz;lia))). }
 rewrite Sz'. unfold rowsT in Rw |- *. cbv zeta in Rw |- *. rewrite F',r0,r1,r2,<-Ab. change (gW r') with (gW r). exact Rw.
Qed.
