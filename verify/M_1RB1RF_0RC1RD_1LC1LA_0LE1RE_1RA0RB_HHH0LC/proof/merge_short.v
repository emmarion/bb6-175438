(* The numbers of a refused contact of the root, and one visit of a slot from a trail. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia Znumtheory Zpow_facts.
From L3 Require slot_law child_of_merge level_death list_read margin_range pair_first pair_three price_charge_at register_residue register_state
 route_form route_slot row_after_cut row_ascent row_gaps size_costs size_level slot_two_read slot_two_words strip_head token_formula token_tests
 token_window trail_end trail_turn turn_half slot_above stop_opening pair_turn size_regular root_date_index row_tenth root_free.
From L3 Require Import child_enter merge_token row_visit slot_clear stop_price token_balance visit_step.
Import ListNotations.

Import slot_two_read slot_clear_numbers size_level token_formula token_window pair_turn merge_token stop_price pair_place row_visit register_state
 trail_end pair_first level_death pair_three list_read route_form route_slot root_date_index.
Local Open Scope Z_scope.
(* The numbers of the block behind the last turn. Its price y has settled last digits like the price of a row (block_adic), above the same floor;
   the gap between its halves is a train cost of the two prices before y (stop_fee), and the price is past the merge (block_lands). *)
Local Notation chargeAt := price_charge_at.chargeAt.
Local Notation L6K k := (size_regular.size_regular.L6K k).
Local Notation N4 := (1021*256*1021).
(* The gap behind the first word of a turn. *)
Definition gapSize ka w := 4000*(p4 (PK ka)*p4 (PK ka))<=Z.of_N w<=40*p4 (upperP ka) /\ Z.of_N w mod 4=3.
Lemma gap_two ka i t j d : (3<=ka)%nat -> merge_token.enables ka j d -> gates ka i t ->
 gapSize ka (row_ascent.hold (PK ka) (token_balance.carried ka i t-2) (remT ka j (2+d)%nat)).
Proof.
 intros K One A.
 destruct (turn_half.carried_token _ _ _ K (gates_full _ _ _ A)) as ((T1 & T2) & T3).
 pose proof (merge_token.pair_walk.enabled_rem _ _ _ K One) as X0. cbv zeta in X0.
 pose proof (size_costs.regP ka K) as R.
 pose proof (register_size.L_A (PK ka)) as EL.
 pose proof (size_costs.A_big _ R) as Big.
 set (a:=(p4 (PK ka))%Z) in *.
 unfold gapSize,row_ascent.hold,row_gaps.gz. rewrite (size_costs.KR_R _ R),(size_costs.UK_R _ R). fold a. change (row_visit.Pnx (PK ka)) with (upperP ka) in T2. split;lia.
Qed.
Definition blockW k : Z := 1010*p4 k-107.
(* At a date with i >= 4*t+6 the amount has the exponent s = 4*i-6-8*t, hence s >= 8*t+18. With 1021^t <= 2^(10*t) this bounds pK by s. *)
Lemma amount_band k i t : (3<=k)%nat -> (4*t+6<=i)%nat -> 2^pK k<=7*(N4*amount k i t) -> 2*pK k<=5*(4*Z.of_nat i-6-8*Z.of_nat t).
Proof.
 intros K I M. unfold amount,Yq in M. replace (2+t-2)%nat with t in M by lia. set (s:=4*Z.of_nat i-6-8*Z.of_nat t) in *. set (d:=Z.of_nat t) in *.
 assert (C0:0<=size_level.cqK k<=2^(2*Z.of_nat k+5)).
 { unfold size_level.cqK. rewrite Z.pow_add_r,Z.pow_mul_r by lia. change (2^2) with 4. change (2^5) with 32.
   rewrite <-p4_eq. pose proof (compare_p4 3 k K:64<=p4 k). lia. }
 assert (D0:0<=1021^d<=2^(10*d)) by (rewrite Z.pow_mul_r by lia;split;[apply Z.pow_nonneg|apply Z.pow_le_mono_l];lia).
 assert (B:2^pK k<=2^(42+(2*Z.of_nat k+5)+10*d+s)).
 { rewrite !Z.pow_add_r by lia. apply (Z.le_trans _ _ _ M). rewrite !Z.mul_assoc. apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;lia|].
   apply Z.mul_le_mono_nonneg;[lia| |lia..]. rewrite Z.pow_add_r in C0 by lia. change (2^42) with 4398046511104. lia. }
 apply Z.pow_le_mono_r_iff in B;[|lia|lia]. pose proof (pair_three.pK_wide k K).
 lia.
Qed.
(* The digits of a price of the block: with an exponent of Y far above the floor, 15 x + W is a multiple of its power of four. *)
Lemma block_digits k i j : (3<=k)%nat -> expOK i j -> 2*pK k<=5*(4*Z.of_nat i-6-8*Z.of_nat (j-2)) ->
 slot_clear_numbers.digits (PK k) (slot_clear.floorR k 0) (blockW k) (remT k i j).
Proof.
 intros K E S. pose proof (pair_three.pK_wide k K) as N. pose proof (token_window.rem_exact k K i j E) as R. unfold unitK in R. cbv zeta in R. assert (Pe:PK k=(2*P0K k+2)%nat) by reflexivity.
 pose proof (uK_l k ltac:(lia)) as U. pose proof (pK_l k) as Pl. split;[|split].
 - replace (15*remT k i j+blockW k) with (Yq k i j*((20*2^pK k+1)*(480*2^pK k*2^pK k-1))-2^pK k*120) by (unfold blockW in *;lia).
   rewrite !p4_eq,token_tests.pow4_2 by lia. apply Z.divide_sub_r;apply Z.divide_mul_l;[unfold Yq;apply Z.divide_mul_r|];apply size_costs.pow_divide;unfold slot_clear.floorR,pK in *;lia.
 - exists (1010*Z.of_N (lK k)+301). unfold blockW. lia.
 - assert (Sq:480*pK k<=pK k*pK k) by (apply Z.mul_le_mono_nonneg_r;unfold pK in *;lia). unfold blockW,pK in *. rewrite Pe. lia.
Qed.
Theorem block_adic k i t : (3<=k)%nat -> (4*t+6<=i)%nat -> 11*2^pK k<=75*amount k i t -> adicAt (PK k) (slot_clear.floorR k 0) (remT k i (2+t)).
Proof.
 intros K I M. split;[exact (slot_clear.floors k 0 K)|]. exists (blockW k). pose proof (Z.pow_nonneg 2 (pK k) ltac:(lia)).
 apply block_digits;[exact K|unfold expOK;lia|]. replace (2+t-2)%nat with t by lia. apply amount_band;[exact K|exact I|lia].
Qed.
(* The two prices before a refused contact of the second half have the same digits. *)
Theorem stop_clear k j d x : (3<=k)%nat -> (4*d+8<=j)%nat -> x<>Opening -> stopAt k j d true x -> sameDigits (PK k) (slot_clear.floorR k 0) (remT k (j+2) (S (2+d))) (remT k (j+4) (S (2+d))).
Proof.
 intros K J X St. destruct (stop_amount k j d true x K St X) as (_ & _ & M). cbn [halfIndex halfAge] in M. replace (j+4+2)%nat with (j+6)%nat in M by lia.
 rewrite (turn_amount k j d (proj1 St)) in M. pose proof (Z.pow_nonneg 2 (pK k) ltac:(lia)). pose proof (amount_band k j d K ltac:(lia) ltac:(lia)) as V.
 exists (blockW k). split;(apply block_digits;[exact K|unfold expOK;lia|lia]).
Qed.
(* The price is past the merge. *)
Theorem block_lands k i t : (3<=k)%nat -> expOK i (2+t) -> 11*2^pK k<=75*amount k i t -> let P:=PK k in 352*p4 P<15*chargeAt P (remT k i (2+t)).
Proof.
 intros K E Low P. set (y:=remT k i (2+t)).
 pose proof (token_window.rem_exact k K i (2+t) E) as D. fold (amount k i t) y in D. pose proof (uK_l k ltac:(lia)) as Ul. pose proof (pK_l k) as Pl.
 assert (X:p4 P=16*(2^pK k*2^pK k*2^pK k*2^pK k)) by exact (token_window.width k).
 pose proof (token_tests.A_big k K) as (Ab & Ab2). pose proof (token_tests.u_le k K) as U.
 assert (Pe:Z.of_nat P=2*pK k+2) by (unfold P,PK,pK;lia).
 set (V:=unitK k) in *. assert (Ev:V=9600*(2^pK k*2^pK k*2^pK k)+480*(2^pK k*2^pK k)-20*2^pK k-1) by (unfold V,unitK;ring). clearbody V. set (a:=2^pK k) in *. set (Y:=amount k i t) in *.
 assert (A2:1048576*a<=a*a) by (clear - Ab;nia). assert (A3:1048576*(a*a)<=a*a*a) by (clear - Ab;nia).
 assert (B0:0<=V) by (clear - A2 A3 Ab Ev;lia).
 pose proof (Z.mul_le_mono_nonneg_l _ _ V B0 Low) as M0.
 clear - M0 D U Ul Pl Ev A2 A3 Ab Ab2 Pe X;unfold chargeAt in *;lia.
Qed.
Local Open Scope nat_scope.
(* A head that is not full stands behind a token above the cap. *)
Lemma next_cap k i t : 3<=k -> 2<=t -> expOK i (2+t) -> (15*Yq k i (2+t)<4*2^pK k)%Z -> (capK k<=tokJ k i (t+1))%Z.
Proof.
 intros K T E Lean. apply (proj2 (token_tests.cross_Y k K i (t+1) ltac:(unfold token_tests.expZ,expOK in *;lia))).
 pose proof (Yq_step k i (t+1) ltac:(lia) ltac:(unfold token_tests.expZ,expOK in *;lia)) as J.
 replace (S (t+1)) with (2+t) in J by lia. pose proof (Z.pow_nonneg 2 (pK k) ltac:(lia)). lia.
Qed.
Import slot_two_words register_residue row_visit.
(* A head is full exactly when its price is at the toll. *)
Lemma head_full k i t : 3<=k -> expOK i (2+t) -> (remT k i (2+t)<price_register.tollL (PK k) <-> 15*amount k i t<4*2^pK k)%Z.
Proof.
 intros K E. pose proof (tok_div3 k i (2+t)). pose proof (trail_turn.K14 k K). pose proof (token_tests.full_Y k K i (2+t) ltac:(unfold token_tests.expZ,expOK in *;lia)). unfold amount. lia.
Qed.
(* What the gap of the slot holds. Behind an opening crossing it is a bare gap, and behind it nothing or one older word. Only behind a paid merge the head
   may not be full, and there the gap has the room for its landing. *)
Definition openToken k i t g := margin_range.ranged (upperP k) g /\ rN g=3 /\ (mergeOK k i t -> (12*register_size.p4 (PK k)+64<=Z.of_N g)%Z).
Lemma opening_shape k i t g b : 3<=k -> merge_token.enables k i t -> (2^pK k<=5*amount k (i+2) t)%Z -> openToken k i t g -> oldAt (PK k) 3 b ->
 slot_above.slotShape (PK k) (slot_clear.floorR k 0) (remT k (i+2) (2+t)) 0 0 (g,None,b).
Proof.
 intros K (Ex & _) Bad (Gr & Rg & Big) Old. assert (Ex2:expOK (i+2) (2+t)) by (unfold expOK in *;lia).
 split;[exact Gr|]. cbn [endGap]. rewrite Rg. split;[exact Old|]. intro Top. apply (head_full k (i+2) t K Ex2) in Top.
 assert (Tok:(tokJ k (i+2) (2+t)<capK k)%Z) by (apply Z.nle_gt;intro C;apply (token_tests.cross_Y k K) in C;[unfold amount in Bad;lia|unfold token_tests.expZ,expOK in *;lia]).
 assert (M:mergeOK k i t) by (split;[exact Ex|unfold amount in *;rewrite (Yq_shift k i (2+t) Ex) in Top;lia]). specialize (Big M).
 pose proof (tok_div3 k (i+2) (2+t)). pose proof (trail_turn.K14 k K). rewrite root_free.cap_small in Tok. pose proof (size_costs.regP k K) as Rk.
 pose proof (row_tenth.ap_form _ Rk). pose proof (row_tenth.toll_form _ Rk). pose proof (size_costs.A_big _ Rk). lia.
Qed.
Local Open Scope Z_scope.
(* The gap w of the slot: wide in the first half, the train cost of the two prices before in the second. *)
Theorem stop_fee k j d four x w b : (3<=k)%nat -> (match b with Some _=>true | None=>false end)=four -> stopAt k j d four x -> x<>Opening ->
 (if four then w=child_of_merge.cycleGap k j (2+d) else gapSize k w) ->
 (4*d+8<=j)%nat -> oldAt (PK k) 3 b -> forall y,slot_above.slotShape (PK k) (slot_clear.floorR k 0) y (remT k (j+2) (S (2+d))) (remT k (j+4) (S (2+d))) (L6K k,Some w,b).
Proof.
 intros K Eb St X G J Old y. pose proof (proj1 St) as Ex.
 pose proof (size_costs.A_big _ (size_costs.regP k K)) as Big.
 pose proof (row_after_cut.next_square (PK k)) as Sq.
 set (X2:=p4 (PK k)*p4 (PK k)) in *. assert (B2:1000000*p4 (PK k)<=X2) by (unfold X2;apply Z.mul_le_mono_nonneg_r;lia).
 assert (B4:X2*1000000<=X2*X2) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (W:Z.of_N w mod 4=3 /\ 256*X2<=Z.of_N w<=64*register_size.p4 (row_visit.Pnx (PK k)) /\ (four=false -> 446*X2<=Z.of_N w)).
 { destruct four.
   - subst w. pose proof (full_enabled k _ _ K (first_made k j d x St)) as M2. pose proof (proj1 (stop_amount k j d true x K St X)) as O4. cbn [halfIndex halfAge] in O4.
     pose proof (merge_token.pair_walk.enabled_rem _ _ _ K M2) as (X0 & U0). pose proof (merge_token.pair_walk.enabled_rem _ _ _ K O4) as (Y0 & V0). change (2+S d)%nat with (S (2+d)) in *.
     pose proof (token_window.rem_four k K (j+2) (S (2+d)) ltac:(unfold expOK in *;lia)) as D1.
     unfold child_of_merge.cycleGap.
     assert (A0:8*p4 (PK k)<=11*p4 (PK k)) by lia.
     destruct (slot_law.fee_law (PK k) (size_row.size_row.regA_PL k 0 K) (merge_token.pair_walk.scale_four k K) _ _ (conj X0 (Z.le_trans _ _ _ U0 A0)) (conj Y0 V0)) as (F & D2).
     fold X2 in F. split;[lia|]. split;[lia|discriminate].
   - destruct G as ((L & U) & M). unfold pair_place.upperP in U. fold X2 in L. split;[exact M|]. split;lia. }
 destruct W as (M & (L & U) & Wide). assert (R3:register_residue.rN w=3%nat) by (apply (register_residue.rN_of _ 3);exact M).
 split;[unfold margin_range.ranged;cbn [endGap];change (row_visit.Pnx (PK k)) with (upperP k) in *;lia|].
 cbn [endGap]. rewrite R3. split;[exact Old|]. split;[reflexivity|]. split.
 - unfold slotFee. split;[exact U|]. destruct b;[subst four|exact (Wide (eq_sym Eb))].
   split;[exact G|]. split;(apply (rem_nonneg k);[exact K|unfold expOK in *;lia]).
 - intro O. destruct b;[subst four|contradiction]. exact (stop_clear k j d x K J X St).
Qed.
Local Open Scope nat_scope.
(* The refused contact of the turn q stands at a slot v. The phase of v, from 0 to 3, says everything else: so many pairs lie between the first one of the
   turn and the contact, and every object of the slot has taken one more token. An opening crossing has the phase 0 or 2, the other contacts 1 or 3. *)
Definition slotStop o m q R src := exists G a b x1 x2,let k:=S m+2 in let P:=PK k in let v:=(G,a,b) in let f:=visit_slot.phaseR v in
 let t:=length (slotTail P v)+countO o (S (S q)) in let i:=indexO o (S (S q))+2*f in
 pair_three.slot m o (f+pairsO o q) t G (Lres m) (tapeA P a (tapeB P b R)) src /\ (11*2^pK k<=75*amount k i t)%Z /\
 slot_above.slotShape P (slot_clear.floorR k 0) (remT k i (2+t)) x1 x2 v.
(* One visit of a slot from a trail. A head that is full dies in the trail and leaves the first gap whole (route_slot.trail_exit). Any other makes its turn
   at the slot, like the visit of a row (stop_opening.strip_scan.stops), and the next head, 256 times as dear, dies in full and reads the list that this leaves.
   Both ways the register comes back with the same width: each object of the slot counts as turns of P + 3 cells. *)
Theorem slot_read {c o m} (RT:Route c o m) q R src : 2*pairsO o q+18<=cntA m o -> slotStop o m q R src -> reaches c m (leavesAt c m (stop_opening.stop_opening.widthAt RT q)) R src.
Proof.
 intros Space (G & a & b & x1 & x2 & Sl & Low & Shape). set (k:=S m+2) in *. set (P:=PK k) in *. set (V:=(G,a,b)) in *.
 set (p:=pairsO o q) in *. set (s:=countO o (S (S q))) in *. set (h:=visit_slot.phaseR V+p) in *. set (t:=length (slotTail P V)+s) in *. set (a1:=firstIndex o h). set (i:=a1-2).
 assert (K:3<=k) by (unfold k;lia).
 assert (Dates:2<=t /\ 2*h+12<=cntA m o /\ 4*t+4<=i /\ indexO o (S (S q))+2*visit_slot.phaseR V=i+2).
 { unfold t,h,i,a1,s,p,V,firstIndex,pairsO,indexO,countO in *. clear - Space. destruct a,b,o;cbn [visit_slot.phaseR slotTail older length origin Nat.add] in *;lia. }
 destruct Dates as (T2 & N & I4 & Ec). rewrite Ec in Low,Shape.
 change (reaches c m (leavesAt c m (exitW RT (turnsLeftO o m p) s)) R src).
 assert (Ex2:expOK (i+2) (2+t)) by (unfold expOK;lia).
 pose proof (slot_trailO o m h t _ _ _ _ ltac:(lia) ltac:(lia) ltac:(unfold expOK in *;fold k a1 i;lia) Sl) as Start. fold k a1 in Start.
 pose proof (proj1 Sl) as Cap. fold k a1 i in Cap. rewrite (Nat.add_comm 1 t) in Cap. clear Sl.
 pose proof (size_row.size_row.regA_PL k 0 K:size_row.size_row.RegA P) as RA. pose proof (proj1 (proj1 RA)) as P1.
 pose proof (Z.pow_nonneg 2 (pK k) ltac:(lia)) as Ps.
 destruct (Z_lt_ge_dec (15*amount k (i+2) t) (4*2^pK k)) as [Lean|Full].
 - destruct (slot_above.unpaid_slot P _ _ x1 x2 V RA (block_adic k (i+2) t K ltac:(lia) Low) ltac:(pose proof (token_window.rem_four k K _ _ Ex2);lia)
     (proj2 (head_full k _ t K Ex2) Lean) (block_lands k _ t K Ex2 Low) Shape) as (g & l & Turn & After). pose proof (next_cap k (i+2) t K T2 Ex2 Lean) as Cap2.
   assert (Fits:list_read.fits k (S a1)) by (apply (list_fits o m);unfold a1,firstIndex;clear - N;lia). assert (Ea:a1=i+2) by (unfold i in *;lia).
   rewrite (left_pair k a1 _ K Fits) in Start.
   destruct (trail_turn.trail_turn k K a1 t (t-1) _ _ g [] (tapeOf l R) _ src Fits ltac:(lia)
     ltac:(fold i;replace (t-1+2) with (t+1) by lia;exact Cap2) ltac:(replace (t-S (t-1)) with 0 by lia;fold i;replace (t-1+3) with (2+t) by lia;exact (Turn R)) Start) as (c1 & Run & At).
   refine (reaches_after _ _ _ _ _ _ (progress_evstep _ _ _ Run) _). replace (t-1+1) with t in At by lia.
   assert (Eh:firstIndex o (S h)=a1+2) by (unfold a1,firstIndex;lia). assert (Ei:a1+2-2=i+2) by lia.
   apply (trail_exit RT p s V 1 g l R c1 (le_n _));change (1+(visit_slot.phaseR V+p)) with (S h);fold k P t;rewrite ?Eh,?Ei;[lia|lia| |exact Cap2|exact After|exact At].
   apply (token_tests.full_Y k K (i+2+2) (t+2) ltac:(unfold token_tests.expZ,expOK in *;lia)). rewrite (Nat.add_comm t 2),(Yq_shift k (i+2) (2+t) Ex2). unfold amount in Low. lia.
 - replace (tapeA P a (tapeB P b R)) with (tapeOf (slotTail P V) R) in Start by (destruct a,b;reflexivity).
   refine (trail_exit RT p s V 0 G (slotTail P V) R src (Nat.le_0_l _) ltac:(change (2*h+10<=cntA m o);lia) I4 _ Cap (conj (slot_above.shape_fits P _ _ x1 x2 V ltac:(lia) Shape) eq_refl) Start).
   apply (token_tests.full_Y k K (i+2) (t+2) ltac:(unfold token_tests.expZ,expOK in *;lia)). rewrite (Nat.add_comm t 2). unfold amount in Full. lia.
Qed.
