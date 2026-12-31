(* 6 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import b2_to_s3_walk d0_to_e18_cycle e111_conv_to_int e122_to_i44_rear e15_to_e17_bval e237_to_xx0_contact e35_to_e702_origin
 e37_to_e127_toti e38_to_e239_charge e478_to_e478_gen e54_to_e90_res e556_to_i44_tape e702_to_xd9_head e772_bounds_to_bounds e774_to_e775_base
 e774_to_xu9_res e9_to_e16_pi v07_to_xw2_touch w58_to_xw2_room.
From L3 Require lin3b1_jump lin3e105_skel lin3e707_cost lin3e93_sweep.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3xu3_num.
(* the numbers of the tape left by the shorter child, for the whole band 352 X < 15 A <= 472 X and every stopping size n of priceSeek.
   No route, no level: the register size P and the price x are variables. *)
Import lin3b1_jump lin3e35_hcr lin3e9_unit lin3e17_law lin3e38_sz lin3e105_skel lin3v07_zero lin3e93_sweep lin3e774_residue lin3e775_bill
 lin3e775_walk lin3e20_zone.
Local Opaque p4 KR LpN cK.
Lemma rN_of g r : (r<4)%nat -> (rN g=r <-> Z.of_N g mod 4=Z.of_nat r).
Proof.
 intro H. unfold rN. split;intro E.
 - rewrite <-E,N_nat_Z,N2Z.inj_mod. reflexivity.
 - apply Nat2Z.inj. rewrite N_nat_Z,N2Z.inj_mod. exact E.
Qed.
(* the square of the stopping scale is at least X/16 *)
Lemma stop_square P n : (P mod 4=0)%nat -> (n<=P)%nat -> (P<=2*n+3)%nat -> scale P<=16*(scale n*scale n) /\ scale n<=scale P.
Proof.
 intros M L U. split.
 - rewrite <-scale_add. change 16 with (scale 2). rewrite <-scale_add. unfold scale. apply Z.pow_le_mono_r;[lia|].
   pose proof (Nat.div_mod P 4 ltac:(lia)). lia.
 - unfold scale. apply Z.pow_le_mono_r;lia.
Qed.
Lemma pnx_big P : p4 (Pnx P)=65536*((scale P*scale P)*(scale P*scale P)).
Proof.
 rewrite p4_eq. change (4^Z.of_nat (Pnx P)) with (scale (Pnx P)). unfold Pnx.
 replace (4*P+8)%nat with (((P+P)+(P+P))+8)%nat by lia. rewrite !scale_add. change (scale 8) with 65536. ring.
Qed.
(* Only the last token and the cost remain to be bounded. All earlier
   markers are already covered by the descent invariant. *)
Theorem back_marks P n T : RegSz P -> lin3e39_sz.ChSz P -> (P mod 4=0)%nat ->
 lin3xu9_mark.shortStop P n T -> let cost:=shortCost (P+(P-n)) n T in
 (rN (Z.to_N (shortToken n T-2))=0%nat /\ p4 P<=Z.of_N (Z.to_N (shortToken n T-2))<=64*p4 (Pnx P)) /\
 0<=cost<=274*(scale P*scale P) /\ cost mod 4=0 /\
 15*cost=480*(scale n*(-T))+256*(scale n*scale n)+90*Z.of_nat P+104.
Proof.
 intros R Ch M (N & U & T0 & T8 & T4) cost. unfold cost. rewrite (lin3v08_short.short_cost_form P (P+(P-n)) n T Ch ltac:(lia)).
 destruct (stop_square P n M N U) as [Sq Le].
 pose proof (A_big P R) as B. pose proof (n_A P R) as H. pose proof (proj1 R) as P0.
 change (4^Z.of_nat P) with (scale P) in B,H. set (X:=scale P) in *.
 destruct (lin3xu9_price.gap_range X n T ltac:(lia) Le B ltac:(lia) T4) as (E0 & Eu & R0 & G).
 assert (XX:1000000*X<=X*X) by (apply Z.mul_le_mono_nonneg_r;lia).
 split.
 - split;[exact R0|]. rewrite p4_eq,pnx_big. fold (scale P). fold X.
   assert (X4:X*X<=X*X*(X*X)) by (rewrite <-(Z.mul_1_r (X*X)) at 1;apply Z.mul_le_mono_nonneg_l;lia).
   lia.
 - split;[lia|]. split.
   + pose proof (lin3xh4_merge.even_mod n T).
     apply Nat.Lcm0.mod_divide in M. destruct M as [z M]. clear - M H0. lia.
   + rewrite Z.mul_opp_r. pose proof (lin3xh4_merge.even_form n T). lia.
Qed.
(* Test the longest word once. Each shorter word, on either reader,
   only decreases the label and thus the combined cost. *)
Definition pays P n T g r :=
 Z.of_N g mod 4=Z.of_nat r /\
 shortE n T+8*Z.of_N (LpN (2*P+2))+12+p4 P<=Z.of_N g.
Lemma pays_of_room P n T g r : (1<=P)%nat -> (n<=P)%nat ->
 Z.of_N g mod 4=Z.of_nat r ->
 p4 P<=Z.of_N g-4-shortCost (P+(P-n)) n T-Z.of_N (bnE (2*P+2)) ->
 pays P n T g r.
Proof.
 intros H N M L. pose proof (lin3xu9_price.cost_sum false (P+(P-n)) n T) as S.
 cbn [lin3xw2_room.needB lin3xw2_room.topB] in S.
 replace (P+(P-n)+n+2)%nat with (2*P+2)%nat in S by lia. split;[exact M|lia].
Qed.
Lemma need_form P : RegSz P -> lin3e39_sz.ChSz P -> 3*Z.of_N (bnE (2*P+2))=512*(scale P*scale P)-18*Z.of_nat P-20.
Proof.
 intros R Ch. rewrite (lin3xd0_room.bnE_form P Ch ltac:(pose proof (proj1 R);lia)).
 pose proof (pow4_L (2*P+2)) as E. change (4^Z.of_nat (S (2*P+2))) with (scale (S (2*P+2))) in E.
 replace (S (2*P+2)) with ((P+P)+3)%nat in E by lia. rewrite !scale_add in E. change (scale 3) with 64 in E. lia.
Qed.
Theorem rest_ok P n T fee : RegSz P -> lin3e39_sz.ChSz P -> (n<=P)%nat ->
 446*(scale P*scale P)<=Z.of_N fee -> rN fee=3%nat ->
 shortCost (P+(P-n)) n T<=274*(scale P*scale P) -> pays P n T fee 3.
Proof.
 intros R Ch N Fl Fr Cb. pose proof (need_form P R Ch) as Nd. pose proof (A_big P R) as Bg.
 change (4^Z.of_nat P) with (scale P) in Bg. pose proof (proj1 R) as P0.
 apply pays_of_room;[lia|exact N|apply (rN_of _ 3 ltac:(lia));exact Fr|].
 rewrite p4_eq. fold (scale P). set (X:=scale P) in *.
 assert (XX:1000000*X<=X*X) by (apply Z.mul_le_mono_nonneg_r;lia). lia.
Qed.
End lin3xu3_num.

Module lin3xu3_core.
(* The reading behind the shorter child, for every route.
   Tape: two markers C0 and G, the frozen child word of size 2P+2 (WOv (2P+3)), the rest g1 of the fee; then either nothing more of this row (case I) or the older frozen word of size 2P+3 (case II).
   x = the head digit the register carries on KE / KV: x = 1 on the pinch, the fold and the line , x = 0 on the child.  No stop, no root, no row, no level. *)
Import lin3e714_train lin3i03_meter lin3b2_rle lin3e20_zone lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4.
(* readFrom lo hi : from the front fr the slot S0 is read, the exit front is f, and the width grows by lo to hi. *)
Definition readFrom lo hi Rm x P fr f (S0:list run->list run) : Prop := forall w s,Pnx P+P/8<=w -> w+Rm<=limit P -> lin3f27_link.standsAt x P fr w s ->
 exists o l e y,StepM s o l e /\ lin3f27_link.standsAt x (Pnx P) f y e /\ w+lo<=y<=w+hi /\ forall R,den (S0 R) 0inf=o (den R 0inf).
End lin3xu3_core.

Module lin3xu9_visit.
(* The cascade visit with its sizes, over any residue: lin3xu9_cast.visitBG / visitHG plus the ranges of the markers, of the value and of the number of markers left. endSizes P lo hi ws n T v collects them for lin3xu9_price.marker_trail. *)
Import lin3e772_index lin3e525_tick lin3e775_seed lin3xu2_core lin3e9_unit lin3e38_sz lin3e774_residue lin3e775_base lin3xu2_seed lin3xu9_cast
 lin3xu9_mark.
Local Notation scale := lin3e774_residue.scale.
Local Opaque KR.
Definition endSizes P lo hi ws n T v := shortStop P n T /\ -T<=8*scale P /\ Forall (fun m=>lo<=m<=hi) (ws++[v]).
Local Notation p4 := lin3e93_sweep.p4.
(* The upper entry already has the top label on the stack. Both
   entries add the same suffix and stop by the same test. *)
Lemma finish_visit P j x f r h seen start ws q n T v :
 RegSz P -> (2<=h)%nat -> (h+j<P)%nat -> apart P h x -> onStrip P j x ->
 (j+f<=P<=r)%nat -> Forall (eq (sixLabel P)) seen ->
 arrival P h x j seen start ws q n T v -> first_read P j x ws v ->
 fallsTo P j x (seen++ws) q n T v /\ childOf start ws q n T v /\
 endSizes P (p4 f+2) (64*p4 r) (seen++ws) n T v.
Proof.
 intros Rg H2 J W [Top Slope] (B & R) Pre A Read.
 pose proof (child_after J W Slope A) as Kid. destruct A as (Fall & St & Ed & _).
 pose proof (scale_pos P). assert (X9:x<=9*scale P).
 { pose proof (raise_closed (S j) P ltac:(lia)) as U. rewrite scaleS in U.
   pose proof (scale_pos (S P-S j)). unfold lowStart,chargeAt in Slope. lia. }
 pose proof (scale_mono P r R).
 destruct (label_bounds P j x f (64*scale r) ws v Rg B Top X9 ltac:(lia) Read) as (Cap & All).
 rewrite (raise_last j P),Z.add_assoc in Slope by lia.
 destruct (last_small P h _ (P-j) n T v ltac:(lia) St Ed Slope) as [Stop Size].
 refine (conj Fall (conj Kid (conj Stop (conj Size _)))).
 rewrite !lin3e93_sweep.p4_eq,<-app_assoc. apply Forall_app. split;[|exact All].
 eapply Forall_impl;[|exact Pre]. intros z <-. exact Cap.
Qed.
Theorem slot_visit P h x a b G j f r :
 RegSz P -> (2<=h)%nat -> (h+j<P)%nat -> apart P h x -> lin3e27_merge.contactData P x G a b -> onStrip P j x ->
 (j+f<=P<=r)%nat ->
 let '(ws,(q,n,T,v)):=cascade P j x in
 fallsTo P j x ws q n T v /\ childOf (pos P a b G P) ws q n T v /\ endSizes P (p4 f+2) (64*p4 r) ws n T v.
Proof.
 intros Rg H2 J W Slot On B.
 pose proof (visitBG P h x a b G j Rg H2 J W Slot (proj1 On)) as Vis.
 destruct (cascade P j x) as [ws [[[q n] T] v]]. destruct Vis as [A Read].
 exact (finish_visit P j x f r h [] _ _ _ _ _ _ Rg H2 J W On B (Forall_nil _) A Read).
Qed.
Theorem high_visit P h x a b G i f r :
 RegSz P -> (2<=h)%nat -> (h+S i<P)%nat -> apart P h x -> highSlot P x a b G -> onStrip P (S i) x ->
 (S i+f<=P<=r)%nat ->
 let '(ws,(q,n,T,v)):=cascadeH P i x in
 fallsTo P (S i) x (sixLabel P::ws) q n T v /\ childOf (pos (P-1) a b G P) ws q n T v /\ endSizes P (p4 f+2) (64*p4 r) (sixLabel P::ws) n T v.
Proof.
 intros Rg H2 J W Slot On B.
 pose proof (visitHG P h x a b G i H2 J W Slot (proj1 On)) as Vis.
 destruct (cascadeH P i x) as [ws [[[q n] T] v]]. destruct Vis as [A Read].
 exact (finish_visit P (S i) x f r h [sixLabel P] _ _ _ _ _ _ Rg H2 J W On B ltac:(repeat constructor) A Read).
Qed.
End lin3xu9_visit.

Module lin3xw8b_num.
(* The register cost is bounded by thinF. For either side the
   exceptional set consists of a small gap, near equality to need,
   or a small neighborhood of a boundary of the chosen rung. *)
Import lin3b1_jump lin3e93_sweep lin3e105_skel lin3e20_zone.
Local Notation BQ := lin3e111_marg.BQ.
Local Opaque p4.
Definition thinF P : Z := BQ (lin3e714_train.limit P).
Definition lowW (w:nat) : Z := 16*(Z.of_nat w*Z.of_nat w)+32*Z.of_nat w+28.
Lemma cost_F P q : (q<=lin3e714_train.limit P)%nat -> BQ q<=thinF P.
Proof.
 intro H. unfold thinF,lin3e111_marg.BQ,passesZ. lia.
Qed.
Lemma F_half P : (N.to_nat 512<=P)%nat -> 1000*thinF P<=p4 (P/2).
Proof.
 intro L. pose proof (Nat.div_mod P 2 ltac:(lia)). pose proof (Nat.mod_upper_bound P 2 ltac:(lia)).
 pose proof (lin3e707_cost.fine_cost (P/2) (lin3e714_train.limit P) ltac:(lia)
   ltac:(unfold lin3e714_train.limit;rewrite Nat.pow_2_r;nia)) as C.
 fold (thinF P) in C. assert (0<=thinF P) by (unfold thinF,lin3e111_marg.BQ,passesZ;lia). lia.
Qed.
(* the floor of the small register at any level of the ladder is below the cost of the main register *)
Lemma low_F P w : (w<=2*P+2)%nat -> 1000<=thinF P /\ lowW w<=thinF P.
Proof.
 intro H. unfold thinF,lowW,lin3e714_train.limit,lin3e111_marg.BQ,passesZ. rewrite Nat.pow_2_r,Nat2Z.inj_mul. nia.
Qed.
Lemma polyL_low w : Z.of_nat (lin3w58_life.polyL w+12*w)<=2*lowW w.
Proof. unfold lowW,lin3w58_life.polyL,passes. lia. Qed.
Definition midW w (e:Z) : Prop := 3*Z.of_N (LpN w)-12<e<3*Z.of_N (LpN w)+5*Z.of_nat w.
(* The ladder starts at n = 2P + 2 on KE and one rung lower
   on K1. Both starts use the same exceptional set with that top. *)
Section Ladder.
Variables (P n:nat) (B0:Z) (g1:N).
Definition eL w : Z := Z.of_N g1+8*Z.of_N (LpN w)-B0.
Definition thinL : Prop :=
 let d:=B0-Z.of_N g1 in
 Z.of_N g1<thinF P \/ (-thinF P<d<2*thinF P) \/
 exists w,thinF P<=6*Z.of_N (LpN w) /\ (w<=n)%nat /\ eL w<=6*Z.of_N (LpN w)-11 /\
  (((w<n)%nat /\ -13<eL w<lowW w) \/ midW w (eL w)).
Hypotheses (Hu:(n<=2*P+2)%nat) (Nd:B0=8*Z.of_N (LpN n)-6*Z.of_nat P-4).
(* The top and the amount needed determine the whole ladder.
   A residue is needed only when the original word fits directly. *)
Theorem pickL (need:N) r : B0=Z.of_N need -> (r<4)%nat ->
  (0<Z.of_N g1 -> (Z.of_N g1-B0) mod 4=Z.of_nat r) -> Z.of_N g1<=64*p4 (Pnx P) ->
  thinL \/
  ((need<=g1)%N /\ rN (g1-need)=r /\ thinF P<=Z.of_N (g1-need)<=64*p4 (Pnx P)) \/
  exists w, thinF P<=6*Z.of_N (LpN w) /\ lin3xs8_ladfold.onRung n w g1 need /\
    (w=n -> thinF P<=Z.of_N (g1+8*LpN w-need)).
Proof.
  intros HN R4 Res Up. destruct (low_F P 0 ltac:(lia)) as (K & _).
  destruct (Z_lt_ge_dec (Z.of_N g1) (thinF P)) as [G|G]; [left; left;exact G|].
  destruct (Z_le_gt_dec (B0-Z.of_N g1) (-thinF P)) as [D|D].
  { right. left. split; [lia|]. split; [|lia].
    apply (lin3xu3_num.rN_of _ r R4). rewrite N2Z.inj_sub by lia.
    rewrite <-HN. apply Res. lia. }
  destruct (Z_lt_ge_dec (B0-Z.of_N g1) (2*thinF P)) as [D1|D1]; [left; right; left;lia|].
  (* Shifting the tiled intervals by ten makes e exactly range from
     -12 to 6 Lp(w)-11. A deficit of at least twice the budget
     guarantees enough room at this rung without a second search. *)
  destruct (lin3xs8_ladder.rung_interval (B0-Z.of_N g1-10) 0 n
    ltac:(change (Z.of_N (LpN 0)) with 1;lia) ltac:(rewrite Nat.add_0_l;lia))
    as (w & W & I).
  assert (W2:(2<=w)%nat).
  { destruct w as [|[|w]];[change (Z.of_N (LpN 0)) with 1 in I|change (Z.of_N (LpN 1)) with 5 in I|];lia. }
  assert (E:-13<eL w<=6*Z.of_N (LpN w)-11) by (unfold eL;lia).
  assert (Top:w=n -> thinF P<=eL w) by (intro Eq;unfold eL;rewrite Eq;lia).
  assert (Choice:(((w<n)%nat /\ -13<eL w<lowW w) \/ midW w (eL w)) \/
                 (lowW w<=eL w /\ ~midW w (eL w))).
  { pose proof (low_F P w ltac:(lia)). unfold midW. lia. }
  destruct Choice as [Bad|(Low & Mid)].
  - left. right. right. exists w. split;[lia|]. split;[lia|]. split;[lia|exact Bad].
  - right. right. exists w. split;[lia|]. split;[|intro Eq;specialize (Top Eq);unfold eL in Top;lia].
    pose proof (polyL_low w). pose proof (LpN_eq w).
    unfold midW,eL in *. unfold lin3xs8_ladfold.onRung,lin3w58_desc.bandR. lia.
Qed.
End Ladder.
(* Once the fee is outside the exceptional set, the short word either
   fits and leaves its last digit r, or descends to a rung with enough room. *)
Definition room_side b P p (g:N) r : Prop :=
  let n:=lin3xw2_room.needB b p in
  (n<=g)%N /\ rN (g-n)=r /\ thinF P<=Z.of_N (g-n)<=64*p4 (Pnx P).
Definition rungB b P (g:N) : Prop :=
  let p:=(2*P+2)%nat in
  exists w, thinF P<=6*Z.of_N (LpN w) /\ lin3xw2_room.holdsB b p w g /\
    (w=lin3xw2_room.topB b p -> thinF P<=Z.of_N (g+8*LpN w-lin3xw2_room.needB b p)).
Definition readyB b P (g:N) r : Prop := room_side b P (2*P+2) g r \/ rungB b P g.
End lin3xw8b_num.

Module lin3f80_f55_rows.
(* The head digit of a register: 0 on the child, 1 on every other level. *)
Local Open Scope nat_scope.
Definition head (c:bool) := if c then 1 else 0.

End lin3f80_f55_rows.

Module lin3xv4_link.
(* A register of either head crosses a stack of n rows. It is never lower
   afterwards. *)
Import lin3b2_rle lin3f27_fold lin3e714_train lin3i03_meter lin3f80_f55_rows.
Local Open Scope nat_scope.
Definition stackRead P c n g f out (B:list run->list run) : Prop :=
 forall w s,liftP n P+liftP n P/8+1<=w ->
 w+g+4<=limit P -> lin3f27_link.standsAt (head c) P f w s ->
 exists o l e y,StepM s o l e /\
   lin3f27_link.standsAt (head c) (liftP n P) out y e /\
   w<=y<=w+g /\
   forall T,den (B T) 0inf=o (den T 0inf).

End lin3xv4_link.
