(* The register that crosses the last suffix of a level, on blank tape, on a line and at the first gap. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require child_height frozen_train margin_range reading_step register_end register_state root_free root_turn suffix_cross.
From L3 Require Import pair_start child_enter margin_law merge_token visit_contact.
Import root_turn root_free register_state child_enter suffix_cross merge_token margin_range margin_law register_end frozen_train.
Local Open Scope nat_scope.
Local Opaque BQ.
(* The line's train ends in the death marker. The register behind it crosses the last suffix on blank tape. *)
Theorem line_leaf k q p I B b v l c :
 let f:=visit_contact.sizeD q (p-2) in
 scales3 q (p-2) -> 10<=v -> v+5<=f<=2*v -> (register_end.power p<=Z.of_nat b<=p4 (f-3))%Z ->
 pair_start.middle q I -> (Z.of_nat B<=8*p4 q)%Z -> holding (firstOdd q I) B l (behind true (suffix k (v-1)) true p b) c ->
 crosses (v+f) l c.
Proof.
 intros f Scale V F Gap Mid Cap Hold. pose proof (four_pos v).
 pose proof (register_size.compare_p4 (5+v) f ltac:(lia)) as Ev. rewrite p4plus in Ev. change (p4 5) with 1024%Z in Ev.
 pose proof (register_size.compare_p4 q f ltac:(unfold f,visit_contact.sizeD,child_height.z3;lia)).
 destruct (behind_opens true q p I B b _ (p4 v) l c Scale Mid Cap Gap ltac:(unfold margin_rate.keep;cbn [isV rearKind rearHead];fold f;lia) Hold) as (Hd & V1 & B' & d & Run & Next & M2 & Mass). fold f in Mass. pose proof (four_pos q).
 replace v with (S (v-1)) in M2 at 1 by lia.
 destruct (cross_blank 8 k (v-1) f KE 0 _ _ B' l d ltac:(lia) ltac:(lia) ltac:(lia) ltac:(discriminate) eq_refl (Nat.le_0_l 1) M2 ltac:(lia) Next)
  as (s & w & x & Fits & Paid & End).
 exists s,w,x. split;[lia|]. split;[replace (v+f) with (v-1+f+1) by lia;exact Paid|]. exact (evstep_progress_trans _ _ _ _ Run End).
Qed.
Local Transparent BQ.
Definition lineTail k v := suffix k (v-1).
(* No register, residue or correction is needed on the next line. *)
Lemma short_tail r X k v a st :
 margin r X k (exitHead 0 k) (S v) a st ->
 register_end.endTail st 0inf=lineTail k v.
Proof.
 intros [F _]. destruct st as [[[x Hd] q] Iv]. destruct F as (-> & Len & -> & _).
 unfold lineTail,suffix,suffixAt. cbn [register_end.endTail]. rewrite Len. f_equal.
Qed.
Local Opaque BQ.
(* cross_suffix in the sizes of a row, with blanks behind the suffix *)
Theorem far_end_d4 r P kind h q b p s R :
 (1<=r)%Z -> trainRoom P p -> h<=1 ->
 suffix kind p=R -> margin r (p4 P) KE h q b s ->
 exists obj len st k u b',reading_step.StepOKL s obj len st /\ obj 0inf=R /\
  margin r (p4 P) k (exitHead h k) u b' st /\ q+p+3<=u<=q+p+5.
Proof.
 intros R0 (L & D) Hh <- M. pose proof (four_pos P) as X.
 destruct (cross_suffix r P kind p KE h q b s R0 ltac:(lia) ltac:(discriminate) ltac:(discriminate) Hh M)
   as (a & len & st & k & u & b' & Step & Good & Sz & _ & Len).
 eexists _,len,st,k,u,b'. split;[exact Step|]. split;[exact (suffix_blank kind p a)|]. exact (conj Good Sz).
Qed.
