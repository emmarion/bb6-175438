(* A price just above the merge drops markers strip by strip, and the register that is left is a shorter child. *)
From BusyCoq Require Import Individual62.
From Coq Require Import List NArith ZArith Lia.
From L3 Require rung_need strip_search.
From L3 Require Import frozen_word row_visit size_row wake_level_end.

Module strip_table.
Import price_register size_level size_costs strip_head price_charge_at strip_search register_jump.
Local Open Scope Z_scope.
Local Opaque AP.
Local Transparent AP.
Local Opaque KR.
Local Notation ChSz := size_row.ChSz.
(* The switch of the head charges exactly the digit sum of the next width. *)
Lemma short_charge q n T : let p:=(q+n+2)%nat in
 shortCost q n T=shortE n T+2*Z.of_nat p+6+Z.of_N (word_block.kapG 1 (S p)).
Proof.
 intro p. unfold shortCost. replace (q+n+3)%nat with (S p) by (unfold p;lia).
 unfold fall_early.spill,word_cell_count.Tthr,word_cell_count.k1. rewrite word_top.kapZ_eq. lia.
Qed.
Lemma short_cost_form P q n T : ChSz P -> (q+n=2*P)%nat ->
 shortCost q n T=shortE n T+6*Z.of_nat P+12.
Proof.
 intros Ch E. rewrite short_charge, E.
 replace (S (2*P+2)) with (2*P+3)%nat by lia. pose proof (Ch (2*P+3)%nat 1%N). lia.
Qed.
(* The cascade for every strip index j.
   drops_run    : the register goes to its first negative price and drops a marker there, and so j times more, for any j.
   shortEnd     : behind the last dropped marker the register falls through the whole train and leaves the shorter child; strip_drop.short_endG.
   whole_fall   : or the register falls as a whole train of its own size (value T <= -(8 LpN q + 6)). *)
Definition leftOf (ws:list Z) : list N := rev (map Z.to_N ws).

(* the last marker: the amount is above the toll, and the register falls as a train of its own size q *)
Lemma whole_fall q T : priceOf q T-tollL q= -T-8*Z.of_N (LpN q)-6.
Proof. unfold priceOf,tollL. lia. Qed.
Local Opaque KR.
(* The cascade as one part of a visit, for every strip index j. A climber of size P with price x meets the slot of a row. X = 4^P, A = chargeAt P x, w =
   15A/X.
   Strip j (`onStrip`): (512 - 160/4^j) X < 15A <= (512 - 40/4^j) X, that is 352..472 (j = 0), 472..502, 502..509.5,
   509.5..511.375, ... -> 512.
   The visit leaves j + 1 markers, the token and the word WOv(2P+3-j). If n markers remain, the last step bounds the price by 8·4^n.
   When n = P there was no step and the final price is the starting value plus raise P j.
   There are two contacts, near and far, and one visit for both (strip_drop.visit). No route or level enters. *)
(* Numbers. *)
Definition onStrip P j x := 15*(lowStart P x+raise P j)<8*p4 P /\ 8*p4 P<=15*(lowStart P x+raise P (S j)).
Lemma strip_zero P x : onStrip P 0 x -> 15*chargeAt P x<=472*p4 P.
Proof. unfold onStrip,lowStart. cbn [raise]. rewrite fourS. lia. Qed.
(* A price past the first threshold falls on the first strip whose upper edge reaches it. *)
Lemma strip_at P x N : 352*p4 P<15*chargeAt P x -> 8*p4 P<=15*(lowStart P x+raise P (S N)) ->
 exists j,(j<=N)%nat /\ onStrip P j x.
Proof.
 intro Lo. induction N as [|N IH];intro Hi.
 - exists 0%nat. split;[lia|]. split;[unfold lowStart;cbn [raise];lia|exact Hi].
 - destruct (Z_lt_ge_dec (15*(lowStart P x+raise P (S N))) (8*p4 P)) as [A|A].
   + exists (S N). split;[lia|exact (conj A Hi)].
   + destruct (IH ltac:(lia)) as (j & J & On). exists j. split;[lia|exact On].
Qed.
(* The register stands in the slot at one of two contacts. Near (w <= about 480): it has size P, and nothing is dropped. Far (w > about 480): the
   six-gap marker is dropped already, its label is the first one, and the register behind it has size P - 1. *)
Definition sixLabel P := 6*Z.of_N (LpN P)+2.
Definition sizeAt (far:bool) P := if far then (P-1)%nat else P.
Definition seenAt (far:bool) P := if far then [sixLabel P] else [].
Definition startAt (far:bool) P x := lowStart P x+(if far then 2*p4 (S P) else 0).
Lemma six_scale p : sixLabel p=8*p4 p.
Proof.
 pose proof (register_size.L_A p) as E.
 unfold sixLabel. lia.
Qed.
End strip_table.

Module strip_drop.
Import fall_train raw_register register_head sweep_round train_left word_value(Ew, edg) contact_word price_charge_at strip_search strip_table machine_rules
 sweep_tape register_jump word_block price_register row_gaps size_costs strip_head.
Local Open Scope Z_scope.
(* The register searches for the first negative price, by the same step that merges use (visit_landing.contact).
   There it drops a marker, or, on the last one, falls through the whole train (visit_landing.fresh_fall). *)
Local Opaque KR.
Lemma digits_raise P h i : forall r s,(h+i<=r)%nat -> digits P h s -> digits P h (s+raise r i).
Proof.
 induction i as [|i IH];intros r s H R;cbn [raise];[rewrite Z.add_0_r;exact R|].
 rewrite Z.add_assoc. apply IH;[lia|]. apply (digits_shift _ _ _ 2);[exact R|lia].
Qed.
(* A register that stands in front of n markers goes on until its price is negative. Where it stops depends only on the price and its clock, the label also on the
   first label l0. *)
Theorem search p h x r : digits p h x -> (h<r<=p)%nat -> forall n t Y l0,
 clock p x t n Y -> (h<n)%nat -> (n=p \/ -2*p4 (S n)<=Y) -> exists u T v,
 halted p h x r u T /\ (u<=n)%nat /\ l0<=v<=l0+3*p4 n /\
 forall C,stands (r+t) Y l0 C -> exists C',stands (r+(p-u)) T v C' /\ forall l rr,C l (trainR (dts n) rr) -[tm]->* C' l (trainR (dts u) rr).
Proof.
 intros D R0. pose proof (digits_h _ _ _ D) as H2. pose proof (proj1 D) as Size.
 assert (Mg:10*Z.of_nat p+21<p4 h) by (destruct D as (_ & _ & _ & M);unfold marginSize in M; lia).
 induction n as [|n IH];intros t Y l0 C H Ed;[lia|]. pose proof (proj1 C) as Sum.
 destruct (Z_lt_le_dec Y 0) as [Neg|Pos].
 - exists (S n),Y,l0. destruct (clear_of_zero _ _ _ _ _ _ D C ltac:(lia)) as [N0|N0];[|unfold marginSize in N0;lia].
   pose proof (reserve_big p (r+t) Y ltac:(lia) N0) as Rs. unfold halted. replace (p-S n)%nat with t by lia. split.
   + split;[lia|]. split;[exact C|]. split;[exact N0|].
     split;[exact Rs|exact (conj Ed (clock_four _ _ _ _ _ _ D C))].
   + split;[lia|]. split;[pose proof (four_pos (S n));lia|]. intros A St. exists A. exact (conj St (fun l rr=>evstep_refl _ _)).
 - pose proof (clock_left _ _ _ _ _ _ D C Pos) as [J Left].
   destruct (clear_of_zero _ _ _ _ _ _ D C ltac:(lia)) as [N0|N0];[unfold marginSize in N0;lia|]. pose proof (clock_four _ _ _ _ _ _ D C) as T4.
   destruct (IH (S t) _ (l0+3*Y) (next_clock _ _ _ _ _ C) ltac:(lia) ltac:(right;lia)) as (u & T & v & Cert & Le & Val & Path).
   exists u,T,v. split;[exact Cert|]. split;[clear - Le;lia|]. destruct C as (_ & Low & _). pose proof (four_pos t) as St. rewrite (fourS n) in Low |- *. split;[clear - Low St Val Pos;lia|].
   intros A Sd. assert (W:4*p4 h<=p4 (S n)) by (rewrite <-register_size.fourS;apply compare_p4;lia).
   assert (Ev:Z.odd Y=false) by (rewrite (Z.div_mod Y 4),T4,Z.add_0_r,<-Z.negb_even,Z.even_mul by lia;reflexivity). pose proof (register_size.LpN_Z n) as SL.
   destruct (visit_landing.contact (M:=(r+t)%nat) (Y:=Y) (6*LpN n) ltac:(split;[lia|];split;[lia|rewrite Ev;discriminate]) Sd) as (A1 & S1 & Run). rewrite Ev in S1.
   replace (S (r+t)) with (r+S t)%nat in S1 by lia. replace (4*Y-2+0-Z.of_N (6*LpN n)) with (4*Y-2*p4 (S n)) in S1 by (lia). rewrite Z.add_0_r in S1.
   destruct (Path A1 S1) as (A2 & S2 & Go). exists A2. split;[exact S2|]. intros l rr. rewrite train_left.trainR_S. exact (evstep_trans _ _ _ _ (Run l _) (Go l rr)).
Qed.

(* Behind a dropped marker stands a fresh register. Its price belongs to the seed s + 8*4^r. *)
Lemma fresh_price q T : AP q+2-priceOf q T=T+2*p4 (S q).
Proof. unfold priceOf. pose proof (register_size.LpN_Z q). lia. Qed.
Lemma fresh_seed p h s r u T : digits p h s -> (h<r<=p)%nat -> halted p h s r u T -> let q:=(r+(p-u))%nat in
 digits p h (s+2*p4 (S r)) /\ 15*(T+2*p4 (S q))-8*p4 u=p4 (p-u)*(15*(s+2*p4 (S r))-8*p4 p).
Proof.
 intros Sd R0 (L & (_ & _ & Eq) & _) q. pose proof (digits_h _ _ _ Sd) as H2. split;[exact (digits_shift _ _ _ 2 r Sd ltac:(lia))|].
 assert (U:p4 (S q)=p4 (p-u)*p4 (S r)) by (rewrite <-p4plus;f_equal;unfold q;lia). rewrite U. clear - Eq. lia.
Qed.
(* A register that stands at a negative price T loses a size, and the fresh one stands there. *)
Lemma loses {q T v C} : (1<=q)%nat -> 0<=priceOf q T -> stands q T v C -> exists C',stands (q-1) (T+2*p4 (S q)) (sixLabel q) C' /\
 forall l R,C l R -[tm]->* C' (ls l (btoks [Z.to_N v])) R.
Proof.
 intros Q R0 St. pose proof (fresh_price q T) as F. exists (freshReg q (T+2*p4 (S q))). split.
 - destruct q as [|M];[lia|]. replace (S M-1)%nat with M by lia. exact (fresh_stands M (T+2*p4 (S (S M))) ltac:(lia)).
 - intros l R. change (btoks [Z.to_N v]) with [2;N.to_nat (Z.to_N v)]%nat. rewrite Z_N_nat. exact (stands_fresh (y:=T) (T+2*p4 (S q)) Q ltac:(unfold priceOf in F;lia) ltac:(lia) St l R).
Qed.
(* One induction over the markers dropped: the register searches, drops a marker, and is again a register in front of the markers that are left.
   Every label lies between lo and hi: the first one starts at l0, and every later one at 8 times the scale of its size. *)
Theorem drops_run p h : forall j r s n t Y l0,digits p h s -> (h+j<r<=p)%nat -> clock p s t n Y -> (h<n)%nat -> (n=p \/ -2*p4 (S n)<=Y) ->
 15*(s+raise r j)<8*p4 p -> exists ws u T v,
 halted p h (s+raise r j) (r-j) u T /\ length ws=j /\
 (forall lo hi,lo<=l0 -> lo<=8*p4 (r-j) -> l0+3*p4 n<=hi -> 11*p4 p<=hi -> Forall (fun z=>lo<=z<=hi) (ws++[v])) /\
 forall C,stands (r+t) Y l0 C -> exists C',stands (r-j+(p-u)) T v C' /\
  forall l rr,C l (trainR (dts n) rr) -[tm]->* C' (ls l (btoks (leftOf ws))) (trainR (dts u) rr).
Proof.
 induction j as [|j IH];intros r s n t Y l0 Sd R0 C0 Hn Ed0 Top;
 destruct (search p h s r Sd ltac:(lia) n t Y l0 C0 Hn Ed0) as (u & T & v & St & Le & Val & Run).
 - exists (@nil Z),u,T,v. cbn [raise]. rewrite Z.add_0_r,Nat.sub_0_r. split;[exact St|]. split;[reflexivity|]. split;[|exact Run].
   intros lo hi A _ B _. constructor;[lia|constructor].
 - cbn [raise] in Top |- *. pose proof (raise_nonneg j (r-1)) as Rn. pose proof (digits_h _ _ _ Sd) as H2.
   destruct (fresh_seed p h s r u T Sd ltac:(lia) St) as (Sd1 & Eq). destruct St as (L & _ & _ & Rs & Ed & _). set (q:=(r+(p-u))%nat) in *.
   pose proof (clock_below p (s+2*p4 (S r)) (p-u) u _ ltac:(lia) ltac:(lia) Eq) as C. pose proof (four_pos (S q)) as Sq.
   assert (Q:(q<=p)%nat).
   { destruct Ed as [E|E];[unfold q;lia|]. destruct (Nat.le_gt_cases q p);[assumption|]. destruct C as (_ & B & _).
     pose proof (compare_p4 (S (S u)) (S q) ltac:(lia)) as V. pose proof (four_pos (p-u)). pose proof (four_pos u).
     rewrite (fourS (S u)),(fourS u) in V. rewrite (fourS u) in E. lia. }
   destruct (IH (r-1)%nat _ u (p-u)%nat _ (sixLabel q) Sd1 ltac:(lia) C ltac:(lia) ltac:(lia) ltac:(lia)) as (ws & u1 & T1 & v1 & St1 & Len & All & Run1).
   replace (r-1+(p-u))%nat with (q-1)%nat in Run1 by (unfold q;lia).
   replace (s+(2*p4 (S r)+raise (r-1) j)) with (s+2*p4 (S r)+raise (r-1) j) by ring.
   replace (r-S j)%nat with (r-1-j)%nat by (clear;lia).
   exists (v::ws),u1,T1,v1. split;[exact St1|]. split;[exact (f_equal S Len)|]. split.
   { intros lo hi A B U1 U2. pose proof (compare_p4 (r-1-j) q ltac:(unfold q;clear;lia)). pose proof (compare_p4 q p Q). pose proof (compare_p4 u p (proj2 L)).
     constructor;[lia|]. rewrite six_scale in All. apply All;lia. }
   intros A S1. destruct (Run A S1) as (A1 & S2 & Go1). destruct (loses (q:=q) (T:=T) ltac:(unfold q;lia) ltac:(lia) S2) as (A2 & S3 & Go2).
   destruct (Run1 A2 S3) as (A3 & S4 & Go3). exists A3. split;[exact S4|]. intros l rr. unfold leftOf. cbn [map rev]. rewrite btoks_app,tape_walk.ls_append.
   exact (evstep_trans _ _ _ _ (Go1 l rr) (evstep_trans _ _ _ _ (Go2 l _) (Go3 _ rr))).
Qed.

(* the last marker: the shorter child *)
Definition shortEnd q n T := fall_early.leaves (q+n+3) (shortE n T) (shortToken n T-shortE n T-2*Z.of_nat (q+n+3)-12) (fun g l rr=>
 freshReg q (T+2*p4 (S q)) l (train Long n (N.to_nat g) rr)).
Theorem short_endG p h s r n T :
 digits p h s -> (h<r<=p)%nat -> halted p h s r n T -> 8*p4 p<=15*(s+2*p4 (S r)) ->
 shortEnd (r+(p-n)) n T.
Proof.
 intros Sd R0 St Slope. destruct (fresh_seed p h s r n T Sd R0 St) as (D & Eq). destruct St as (L & Tr & _ & Rs & _). set (q:=(r+(p-n))%nat) in *.
 pose proof (digits_h _ _ _ D) as H2. pose proof (proj1 D) as Size.
 assert (E:(2 | T+2*p4 (S q))) by (pose proof (clock_four _ _ _ _ _ _ Sd Tr);exists (T/2+p4 (S q));lia).
 (* the numbers leave at least 4 * 4^p above 8/15 of the train *)
 assert (A:ample n q (T+2*p4 (S q))).
 { split;[exact E|]. split;[unfold q;lia|]. pose proof (fall_early.fall_price n (T+2*p4 (S q))) as F. destruct D as (_ & _ & D8 & M). unfold marginSize in M.
   pose proof (compare_p4 h n ltac:(lia)) as Hn. pose proof (p4plus n (p-n)) as SA. replace (n+(p-n))%nat with p in SA by lia.
   assert (P4:4096<=p4 p) by (pose proof (compare_p4 6 p ltac:(lia)) as K6;change (p4 6) with 4096 in K6;exact K6).
   split;[|clear - M Hn R0 L;lia]. assert (F':15*fall_early.afterValue n (T+2*p4 (S q))-8=p4 p*(15*(s+2*p4 (S r))-8*p4 p)) by (rewrite SA at 1;rewrite <-Z.mul_assoc,<-Eq;clear - F;lia).
   assert (D4:4<=15*(s+2*p4 (S r))-8*p4 p) by (clear - Slope D8;lia). pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 p) ltac:(clear - P4;lia) D4). clear - H F' P4. lia. }
 refine (fall_early.leaves_from _ _ _ _ _ _ _ (visit_landing.fresh_fall n q _ A ltac:(rewrite <-fresh_price;lia)) (eq_sym (short_exit n q T)) _ (fun g l rr=>evstep_refl _ _)).
 unfold shortToken. pose proof (register_size.LpN_Z q). lia.
Qed.

(* What a fall down strip j leaves, from either contact: j labels ws and a last one v, whose gaps are all in range, and the register at its first negative price T
   in front of n markers. Its size is then P-j+(P-n). *)
Notation fallSize P j n := (P-j+(P-n))%nat.
Definition gapsOf ws := map (fun m=>Z.to_N (m-2)) ws.
Definition fell P h j x ws n T v := length ws=j /\ halted P h (lowStart P x+raise P j) (P-j) n T /\ Forall (margin_range.ranged P) (gapsOf (ws++[v])).
Definition slotAt far P x := stands (sizeAt far P) (startAt far P x) (KR P-3*x+6).
Theorem visit far P h x j :
 RegSz P -> x<=9*p4 P -> (h+j<P)%nat -> (far=true -> (1<=j)%nat) -> digits P h (lowStart P x) -> 15*(lowStart P x+raise P j)<8*p4 P ->
 exists ws n T v,fell P h j x ws n T v /\
  forall C,slotAt far P x C -> exists C',stands (fallSize P j n) T v C' /\
   forall l rr,C (ls l (btoks (leftOf (seenAt far P)))) (trainR (dts P) rr) -[tm]->* C' (ls l (btoks (leftOf ws))) (trainR (dts n) rr).
Proof.
 intros Sz X9 J J1 W Top. unfold slotAt.
 set (r:=sizeAt far P) in *. set (seen:=seenAt far P) in *. set (s:=startAt far P x) in *. set (i:=(j-length seen)%nat).
 assert (Sh:(r+length seen=P)%nat /\ (length seen+i=j)%nat /\ Forall (eq (sixLabel P)) seen /\ digits P h s /\ s+raise r i=lowStart P x+raise P j).
 { unfold i,r,seen,s,sizeAt,seenAt,startAt. destruct far;cbn [length].
   - specialize (J1 eq_refl). destruct j as [|j0];[lia|]. replace (S j0-1)%nat with j0 by lia. cbn [raise].
     split;[lia|]. split;[lia|]. split;[repeat constructor|]. split;[exact (digits_shift _ _ _ 2 P W ltac:(lia))|ring].
   - rewrite Nat.sub_0_r,Z.add_0_r. split;[lia|]. split;[lia|]. split;[constructor|]. split;[exact W|reflexivity]. }
 destruct Sh as (R & L & Six & Sd & Raise). clearbody r seen s i. pose proof (raise_nonneg i r) as Rn.
 destruct (drops_run P h i r s P 0 s (KR P-3*x+6) Sd ltac:(lia) (clock_below P s 0 P s eq_refl ltac:(lia) ltac:(change (p4 0) with 1;ring)) ltac:(lia) (or_introl eq_refl) ltac:(lia))
  as (ws & n & T & v & Last & Len & All & Path).
 rewrite Raise in Last. replace (r-i)%nat with (P-j)%nat in * by lia. rewrite Nat.add_0_r in Path.
 exists (seen++ws),n,T,v. split.
 - split;[rewrite length_app;lia|]. split;[exact Last|]. apply Forall_map.
   pose proof (KR_R P Sz). pose proof (L_A P) as La. pose proof (A_big P Sz) as Big. pose proof (raise_nonneg j P). unfold lowStart,chargeAt in Top.
   pose proof (compare_p4 1 (P-j) ltac:(lia)) as One. change (p4 1) with 4 in One.
   apply (Forall_impl (P:=fun z=>8<=z<=64*p4 P));[intros z Z8;unfold margin_range.ranged;lia|]. rewrite <-app_assoc. apply Forall_app. split;[eapply Forall_impl;[|exact Six];intros y <-;rewrite six_scale;lia|apply All;lia].
 - intros C St. destruct (Path C St) as (C1 & S1 & Go). exists C1. split;[exact S1|]. intros l rr. unfold leftOf. rewrite map_app,rev_app_distr,btoks_app,tape_walk.ls_append. exact (Go _ rr).
Qed.

Lemma short_after {P h x j ws n T v} :
 (h+j<P)%nat -> digits P h (lowStart P x) -> onStrip P j x -> fell P h j x ws n T v -> shortEnd (fallSize P j n) n T.
Proof.
 intros J W [_ Slope] (_ & St & _). rewrite (raise_last j P),Z.add_assoc in Slope.
 exact (short_endG P h _ (P-j) n T (digits_raise P h j P _ ltac:(lia) W) ltac:(lia) St Slope).
Qed.
(* The other end, past the limit 512 X: the register falls as a whole train of its own size. *)
Lemma beyond_strip P j x : (j<=P)%nat -> 512*p4 P<15*chargeAt P x ->
 15*(lowStart P x+raise P j)<8*p4 P.
Proof.
 intros J Hi. pose proof (raise_closed j P ltac:(lia)) as A.
 pose proof (four_pos (S P-j)). rewrite fourS in A. unfold lowStart. lia.
Qed.
End strip_drop.

Module strip_merge.
Import strip_head strip_search.
Local Open Scope Z_scope.
(* Numbers of the short merge at the contact of pair two, 352 < c <= 412: the sizes and residues of the shorter child and of its token. *)
(* Numbers of the shorter child after n of the p levels are left, q + n = 2p. *)
Lemma even_form n T : 15*shortE n T= -(480*(p4 n*T))+256*(p4 n*p4 n)-76.
Proof. unfold shortE. pose proof (fall_early.fall_price n T) as F. lia. Qed.
(* What the shorter child brings does not depend on the place n where the search stopped: the two powers of the clock make one 4^p. *)
Theorem even_value p s t n T : clock p s t n T -> 15*shortE n T=32*(p4 p*(8*p4 p-15*s))-76.
Proof.
 intros (<- & _ & Eq). rewrite even_form. rewrite p4plus in *. apply (f_equal (Z.mul (32*p4 n))) in Eq. lia.
Qed.
Lemma even_mod n T : shortE n T mod 4=0.
Proof. unfold shortE. lia. Qed.
Lemma token_form n T : 3*shortToken n T=3*shortE n T+8*p4 n+22-3*T.
Proof. unfold shortToken. pose proof (register_cells.mass_formula n). lia. Qed.
End strip_merge.

Module strip_gap.
Import register_jump strip_head strip_search.
Local Open Scope Z_scope.
(* What stands behind the cascade, for any register size and any number j of drops.
   cost_sum   : the bill of the shorter child plus the room its frozen word needs is E + 8 L + 8: a multiple of 4 whatever the word's size is (the digit sums cancel). *)
Import rung_need.
Lemma cost_sum side q n T : let p:=(q+n+2)%nat in
 shortCost q n T+Z.of_N (needB side p)=shortE n T+8*Z.of_N (LpN (topB side p))+8.
Proof.
 intro p. assert (P:(2<=p)%nat) by (unfold p;lia).
 pose proof (frozen_word.wake_room (topB side p) p ltac:(unfold topB;destruct side;lia)) as C. fold (needB side p) in C. rewrite frozen_word.fzcl_eq in C.
 pose proof (wake_level_end.fz_cells p).
 pose proof (strip_head.successor_kap p ltac:(lia)).
 rewrite strip_table.short_charge,LpN_eq. fold p. lia.
Qed.
(* At the full length 2P + 2 the cost is known exactly, so the blanks needed are too. *)
Lemma need_at P side : size_row.ChSz P -> Z.of_N (needB side (2*P+2))=8*Z.of_N (LpN (topB side (2*P+2)))-6*Z.of_nat P-4.
Proof.
 intro Ch. pose proof (cost_sum side P P 0) as S. rewrite (strip_table.short_cost_form P P P 0 Ch ltac:(lia)) in S. cbv zeta in S.
 replace (P+P+2)%nat with (2*P+2)%nat in S by lia. lia.
Qed.
End strip_gap.
