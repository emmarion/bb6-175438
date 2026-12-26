(* lin3xy4_raise (stage lin3xy4): ONE MORE VISIT TO ANY ROW BELOW ITS DEADLINE, PAID OR NOT.
     raise_tail : an unpaid row's body after its own date (afterPasses from date + 1 with first marker date / 2) over ANY runs takes the visit of its deadline (the proof of lin3ya6_again.low_again, any row j with j + 4 <= k);
     raise_retry : the same for a row in retry form (paid, or odd and crossing);
     raise_state : for every state of lin3xx7_state with date < deadline : xrowB _ _ false -> xrowB _ _ true at the deadline's own input.
   This is what a Carry row asks of the row above it, whatever that row's state is.  A tied row (date = deadline) is not covered.  Level a variable, no cap, no width, no test. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3xx7_law lin3xx7_state lin3xv4_state lin3xv4_link lin3xv4_visit lin3xu0_row lin3xu0_state lin3xu0_walk lin3xe2_row lin3w36_row lin3f34_rows lin3f27_fold lin3f27_link lin3e771_walk lin3e771_retry lin3e766_growth lin3e766_roll lin3e766_view lin3e664_prefix lin3e695_edge lin3e647_price lin3e729_row lin3e672_lean lin3e573_order lin3e570_row lin3v18_second lin3w18_low.
From Coq Require Import List Arith Lia ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e41_tow lin3e227_upper lin3e570_row lin3e659_bound lin3e716_iter lin3e766_roll lin3e672_lean lin3xu0_state lin3xx7_state.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation Reg := lin3xv4_state.Reg.
Local Notation Lean := lin3xv4_state.Lean.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation retryRow := lin3e766_view.retryRow.
Local Opaque wideMarker lin3e573_order.valueAt tollL rearAfter rowPrice rowIn lin3e594_prefix.passGaps lin3xu0_row.rD lin3xu0_row.rR lin3xu0_row.rU lin3xu0_row.rM lin3e729_caller.returnFields.
Section Row.
Variables k j : nat.
Hypothesis K : 7<=k.
Hypothesis J : j+4<=k.
Local Notation d := (rD k j).
Local Notation r := (rR k j).
Local Notation u := (rU k j).
Local Notation m := (rM k j).
Local Notation P := (dP (rD k j)).
Hypothesis Lt : u<m.
Lemma over_top : (dM d<rowPrice d r u)%Z.
Proof. destruct (lin3xu0_row.date_stop k j K) as (_ & [E|E] & _);[lia|exact E]. Qed.
Theorem raise_tail B : (rowPrice d r u<tollL P)%Z -> walks P (rowIn d r m) [] (afterPasses d r (S u) (u/2) m B) [] (afterPasses d r (S u) (u/2) (S m) B).
Proof.
 intro Cheap. destruct (lin3xu0_row.row_ready k j K J Lt) as (V & L & Rap & Long & Line & Dig).
 apply (lin3e771_walk.next_pass d r (S u) (u/2) m B V Rap Line ltac:(lia)).
 - destruct (lin3e664_prefix.usable d r u V) as (M & Good & _).
   destruct (lt_dec (wideMarker d r u) (u/2)) as [A|A].
   + exfalso. exact (proj1 (Z.lt_nge _ _) Cheap (proj1 (lin3e695_edge.first_iff d r u V Rap) (or_introl A))).
   + replace (u/2) with (wideMarker d r u) by lia. exact Good.
 - exact (lin3e766_growth.restart_visits d r (S j) u V L Rap Long Dig over_top).
Qed.
Theorem raise_retry T : (tollL P<=rowPrice d r m)%Z -> walks P (rowIn d r m) [] (retryRow d r u m T) [] (retryRow d r u (S m) T).
Proof.
 intro Pm. pose proof (lin3xu0_row.row_ready k j K J) as Rd. destruct (Rd Lt) as (_ & _ & Rap & _).
 pose proof (lin3e771_retry.extend_stop d r m u Rap (lin3xu0_row.date_stop k j K) Pm) as More.
 exact (lin3e771_retry.retry_more d r (S j) u m T More (fun _=>Rd Lt) ltac:(lia) Pm).
Qed.
(* the price grows with the date *)
Lemma price_up a b : a<=b -> (rowPrice d r a<=rowPrice d r b)%Z.
Proof.
 intro H. destruct (lin3xu0_row.row_plain k j K J) as (V & _).
 exact (lin3e573_order.mark_order d r a (a/2) b (b/2) (proj1 V) (proj1 (proj2 (proj2 V))) ltac:(apply Nat.Div0.div_le_upper_bound;lia) ltac:(apply Nat.Div0.div_le_upper_bound;lia) H ltac:(apply Nat.Div0.div_le_mono;exact H)).
Qed.
Lemma paid_runs b T : (tollL P<=rowPrice d r u)%Z -> rowsRuns [rowV k j b Paid] T=retryRow d r u (lim k j b) T.
Proof. intro Pd. rewrite (lin3f34_rows.retry_one d r u (lim k j b) T (or_intror Pd)). reflexivity. Qed.
Lemma odd_runs b T : lin3xe2_row.oddRow d r u m -> rowsRuns [rowV k j b Odd] T=retryRow d r u (lim k j b) T.
Proof.
 intros (Od & J1 & Cap & Cheap & _ & H0 & _). symmetry. refine (eq_trans (lin3w36_row.retry_low d r u (lim k j b) T _ Od Cheap Cap _) _).
 - unfold lim. destruct b;lia.
 - intros _. left. rewrite <-(lin3w18_low.half_odd u Od). exact H0.
 - reflexivity.
Qed.
Lemma half_up x : x mod 2=0 -> S x/2=x/2.
Proof. intro E. pose proof (Nat.div_mod_eq x 2) as A. symmetry. apply (Nat.div_unique (S x) 2 (x/2) 1);lia. Qed.
Theorem raise_state st T : xFact k j st -> walks P (rowIn d r m) [] (xrowB k j false st T) [] (xrowB k j true st T).
Proof.
 intro F. destruct st as [[s|]|Sl f];cbn [xFact lin3xv4_state.eFact xrowB lin3xv4_state.erowB] in F|-*.
 - destruct s;cbn [Fact] in F;cbv zeta in F.
   + rewrite !paid_runs by exact (proj2 F). apply raise_retry. exact (Z.le_trans _ _ _ (proj2 F) (price_up u m ltac:(lia))).
   + change (rowV k j false Tall) with (rowV k j false Paid). change (rowV k j true Tall) with (rowV k j true Paid).
     rewrite !paid_runs by exact (proj2 F). apply raise_retry. exact (Z.le_trans _ _ _ (proj2 F) (price_up u m ltac:(lia))).
   + exfalso. lia.
   + destruct F as (_ & O). rewrite !odd_runs by exact O. apply raise_retry.
     destruct O as (_ & J1 & _ & _ & Nx & _). exact (Z.le_trans _ _ _ Nx (price_up (S u) m ltac:(lia))).
   + destruct F as ((Ev & _ & _ & _ & Tl & _) & _). unfold rowV. cbv zeta. cbn [lin3f27_fold.rowsRuns]. unfold lin3f27_link.rowRuns. rewrite (half_up u Ev). exact (raise_tail _ Tl).
   + destruct F as ((Ev & _ & _ & _ & Tl & _) & _). unfold rowV. cbv zeta. cbn [lin3f27_fold.rowsRuns]. unfold lin3f27_link.rowRuns. rewrite (half_up u Ev). exact (raise_tail _ Tl).
 - pose proof F as (_ & _ & _ & _ & _ & Last).
   pose proof (proj2 (lin3xv4_link.band _ _ _ _ _ (lin3xv4_state.lean_date k j K J m F (le_n _) Last))) as Cheap.
   unfold lin3xv4_visit.leanRow. exact (raise_tail _ Cheap).
 - destruct F as (_ & _ & Cheap & _). unfold lin3xx7_law.lawRow. exact (raise_tail _ Cheap).
Qed.
End Row.
