(* 4 former files, each a module of its old name. *)
From L3 Require lin3w11_mass.
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import b2_to_s3_walk c5_to_xv5_slot d0_to_e18_cycle e107_to_e472_return e131_to_f79_base e134_to_i06_rear e137_to_e293_walk e221_to_e308_gate
 e237_to_xx0_contact e270_to_e615_leaf e311_to_e525_entry e318_to_i23_rows e331_to_e709_stage e37_to_e127_toti e38_to_e239_charge e39_to_w48_pow
 e445_to_i49_final e450_to_xw2_fold e478_to_e478_gen e495_to_e498_short e556_to_i44_tape e573_to_e601_four e623_to_w03_size e726_to_xu2_inst e9_to_e16_pi
 exv_to_exv_law f01_to_xw2_walk f80_to_xv9_deep.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3xf5_mark.
Import lin3e653_find lin3e659_bound lin3e9_unit lin3e41_tow lin3e573_order.
Local Open Scope Z_scope.
Local Opaque valueAt.
Lemma marker_two d r u : (1<u/2)%nat -> valueAt d r u 0<=AP (dP d) -> valueAt d r u 1<=AP (dP d) -> (1<wideMarker d r u)%nat.
Proof.
 intros U V W. unfold wideMarker.
 destruct (boundary_spec (fun i=>(valueAt d r u i<=?AP (dP d))%Z) (u/2)) as (L & E & Good).
 destruct (boundary_at (fun i=>(valueAt d r u i<=?AP (dP d))%Z) (u/2)) as [|[|w]];[exfalso|exfalso|lia];
  (destruct E as [E|E];[lia|]);apply Z.leb_gt in E;lia.
Qed.

(* A bounded fee now forces two saved markers one turn earlier. The first
   marker grows by at least 64 between turns. Its neighbour within the same
   turn costs at most four times as much. *)
Lemma previous_two d r i u :
 lin3e725_tag.plainRow d r -> lin3e318_three.rapid d -> dlam d=lin3e39_inst.lamT i ->
 (5<=u)%nat -> valueAt d r u 0-lin3e227_upper.tollL (dP d)<=64*lin3e93_sweep.p4 (dP d) ->
 (1<wideMarker d r (u-1))%nat.
Proof.
 intros Pl Rp El U Fee. destruct u as [|u];[lia|]. replace (S u-1)%nat with u by lia.
 pose proof (proj1 (proj1 Pl)) as D. pose proof (proj1 (proj2 (proj1 Pl))) as Sz.
 pose proof (lin3e665_align.aged_mark d r u 0 D (Nat.le_0_l _)) as Age.
 pose proof (lin3e717_cap.mark_across d r u 0 D ltac:(lia)) as Next.
 pose proof (lin3f56_lean.old_value d r u 0 Pl Rp ltac:(lia)) as Old.
 assert (L:64<=dlam d) by (rewrite El;pose proof (lin3w11_mass.lam_big i);change (2^20) with 1048576 in *;lia).
 pose proof (Z.mul_le_mono_nonneg_r _ _ (valueAt d r u 0) ltac:(lia) L) as Grow.
 pose proof (proj1 (proj2 Rp)) as Kp. pose proof (proj1 Sz) as Big.
 pose proof (lin3h78_wide.ap_form _ Sz). pose proof (lin3h78_wide.toll_form _ Sz).
 pose proof (lin3e38_sz.n_A _ Sz). rewrite lin3e93_sweep.p4_eq in Fee.
 apply marker_two;[apply (Nat.div_le_lower_bound u 2 2);lia|lia|lia].
Qed.
End lin3xf5_mark.

Module lin3exv_edge.
(* What the exact identity of lin3exv_rows gives, for every level k and every row.
   linked k i x x' : the identity between a value x at scale 4^PL k (S i) (i = 0: the root row; i = j+1: row j+2) and the value x' of the next row's
   marker 0. *)
Import List lin3e27_geo lin3e38_lvl lin3e39_inst lin3e40_w4 lin3e41_tow lin3e257_measured lin3e504_hist lin3e547_product lin3e555_order lin3e573_order
 lin3e9_unit lin3w11_mass lin3w11_rows lin3exv_law lin3exv_rows.
Local Open Scope Z_scope.
Local Opaque lamT kapT.
Local Notation Xk k i := (4^Z.of_nat (PL k (S i))).
Definition linked k i x x' : Prop :=
 0<=(lamT i-1)*x+kapT k i /\ mm (lamT i)^3*((lamT (S i)-1)*x'+kapT k (S i))=Sp (lamT i)*Gr (lamT i) (Xk k i)*((lamT i-1)*x+kapT k i).
Definition below k i : Z := 65*4^Z.of_nat (PL k i).
Lemma gain_nn l u i : 2<=l -> 0<=gainAt l u i.
Proof. intro L. unfold gainAt,muL. apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;lia. Qed.
Theorem row_linked k j d r d' r' t : (6<=k)%nat -> isRow k j d r -> isRow k (S j) d' r' -> (3<=t)%nat ->
 linked k (S j) (valueAt d r (4*t) (2*t)) (valueAt d' r' (t-3) 0).
Proof.
 intros K R R' T. split.
 - rewrite (row_mass_at k j d r (4*t)%nat (2*t)%nat R ltac:(lia)). apply Z.mul_nonneg_nonneg;[apply gain_nn,lamT_ge|exact (Z.lt_le_incl _ _ (massR_pos k j ltac:(lia)))].
 - pose proof (four_exact k j d r d' r' t K R R' T) as H. cbv zeta in H. rewrite (proj1 (proj2 (proj2 (proj2 R)))) in H. exact H.
Qed.
Theorem root_linked k d' r' t : (6<=k)%nat -> isRow k 0 d' r' -> (3<=t)%nat ->
 linked k 0 (valueAt (lowD k 3) (due k 0) (4*t-1) (2*t)) (valueAt d' r' (t-3) 0).
Proof.
 intros K R' T. split.
 - rewrite (root_mass_at k (4*t-1)%nat (2*t)%nat K ltac:(lia)). apply Z.mul_nonneg_nonneg;[apply gain_nn,lamT_ge|]. unfold startMass.
   pose proof (lin3w13_rootg.due_nn k (lin3r_rules.le_4_6 _ K)). pose proof (lin3w13_rootg.kap_nn k (lin3r_rules.le_4_6 _ K)). unfold vL. change lam2 with 68317413376. lia.
 - exact (root_four_exact k d' r' t K R' T).
Qed.
Section Bounds.
Variables (k i:nat) (x x':Z).
Hypothesis K : (5<=k)%nat.
Hypothesis Lk : linked k i x x'.
Local Notation X := (Xk k i).
Local Notation E := (below k i).
Local Notation m := (mm (lamT i)).
Lemma sides : m<=X /\ (0<=kapT k i<=(lamT i-1)*E) /\ (0<=kapT k (S i)<=(m*m-1)*(65*X)) /\ m^3*((m*m-1)*x'+kapT k (S i))=Sp (lamT i)*Gr (lamT i) X*((lamT i-1)*x+kapT k i).
Proof.
 split;[|split;[exact (kap_small k i K)|split]].
 - refine (Z.le_trans _ _ _ (mm_small k i K) _). rewrite size_S. assert (1<=4^Z.of_nat (PL k i)) by (apply (Z.pow_le_mono_r 4 0);lia).
   set (y:=4^Z.of_nat (PL k i)) in *. clearbody y. replace (y^4) with (y*(y*(y*y))) by ring. assert (1<=y*(y*y)) by nia. nia.
 - rewrite <-lam_S. exact (kap_small k (S i) K).
 - rewrite <-lam_S. exact (proj2 Lk).
Qed.
Lemma below_nn : 0<=E.
Proof. unfold below. apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]. Qed.
Lemma below_small : 1000000*E<=X.
Proof.
 unfold below. rewrite size_S. assert (A:4^976<=4^Z.of_nat (PL k i)) by (apply Z.pow_le_mono_r;[lia|pose proof (proj1 (regPL k i ltac:(lia)));lia]).
 assert (1000000<=4^976) by (vm_compute;discriminate). set (y:=4^Z.of_nat (PL k i)) in *. assert (B:1000000<=y) by (clear - A;lia). clearbody y. clear A.
 replace (y^4) with (y*(y*(y*y))) by ring. assert (1000000<=y*(y*y)) by nia. nia.
Qed.
(* The identity with its error: x' is 4 (X'/X) x, X' = 65536 X^4, up to a factor between 1-2/m and 1 and the two offsets *)
Theorem four_between : (m-2)*(262144*X^3)*x<=m*(x'+65*X) /\ x'<=262144*X^3*(x+E).
Proof.
 destruct sides as (A & B & C & D). pose proof (lam_big i) as L. split.
 - exact (four_least _ _ _ _ _ _ _ _ L A B C (proj1 Lk) D).
 - exact (four_most _ _ _ _ _ _ _ _ L A B C (proj1 Lk) D below_nn).
Qed.
(* it is not exactly four: strictly below *)

Theorem next_cap c : 0<=c -> x<=c*X -> 1000000*x'<=(4000000*c+4)*4^Z.of_nat (PL k (S (S i))).
Proof.
 intros C0 H. destruct four_between as (_ & U). pose proof below_small as S0. rewrite (size_S k (S i)).
 replace ((4000000*c+4)*(65536*X^4)) with (262144*X^3*(1000000*(c*X)+X)) by ring.
 apply Z.le_trans with (262144*X^3*(1000000*(x+E)));[lia|]. apply Z.mul_le_mono_nonneg_l;lia.
Qed.
Theorem next_quarter : 4*x<=X -> x'<=2*4^Z.of_nat (PL k (S (S i))).
Proof.
 intros H. destruct four_between as (_ & U). pose proof below_small as S0. rewrite (size_S k (S i)).
 assert (A:262144*X^3*(4*(x+E))<=262144*X^3*(2*X)) by (apply Z.mul_le_mono_nonneg_l;lia).
 replace (65536*X^4) with (65536*X^3*X) by ring. lia.
Qed.
End Bounds.
(* Every extra visit has a bounded fee. Only a visit past AP spends the
   first marker, and the preceding date is then handled by previous_two. *)
Definition spentMark d r h : Prop :=
 AP (dP d)<valueAt d r h 0 /\ valueAt d r h 0-lin3e227_upper.tollL (dP d)<=64*lin3e93_sweep.p4 (dP d).
Theorem extra_case k i x d r h : (5<=k)%nat -> dP d=PL k (S (S i)) ->
 linked k i x (valueAt d r h 0) -> x<=15*4^Z.of_nat (PL k (S i)) ->
 valueAt d r h 0<=AP (dP d) \/ spentMark d r h.
Proof.
 intros K Ep Lk C. destruct (Z_lt_le_dec (AP (dP d)) (valueAt d r h 0)) as [E|E];[|left;exact E].
 right. split;[exact E|]. pose proof (next_cap k i x _ K Lk 15 ltac:(lia) C) as U.
 pose proof (proj2 (lin3e297_threshold.costs_positive _
   (proj1 (lin3e42_fast.regA_PL k (S (S i)) ltac:(lia))))) as Pos.
 rewrite Ep,lin3e93_sweep.p4_eq. clear - U Pos. lia.
Qed.
Theorem extra_total k i x d r h : (6<=k)%nat -> isRow k i d r -> (2<=h)%nat ->
 linked k i x (valueAt d r h 0) -> x<=15*4^Z.of_nat (PL k (S i)) ->
 valueAt d r h 0<=AP (dP d) \/ spentMark d r h.
Proof.
 intros K (_ & _ & _ & Ep & _) _. exact (extra_case k i x d r h ltac:(lia) Ep).
Qed.
End lin3exv_edge.

Module lin3xf5_scan.
(* A row with no surviving marker can still be read because its final fee is bounded. *)
Import lin3e41_tow lin3e573_order lin3e659_bound lin3e227_upper lin3e93_sweep lin3e725_tag lin3f80_f26_generic.
Local Opaque wideMarker valueAt lin3e93_sweep.p4.
Lemma spent_fee d r u0 u :
 plainRow d r -> lin3f56_lean.clearOK d r u0 -> u0<=u -> 0<u ->
 lin3exv_edge.spentMark d r u -> feeReady d r u.
Proof.
 intros A Cl U U0 (Ov & B). pose proof (lin3x92_cap.marker_gone d r u Ov) as H0.
 unfold feeReady. rewrite H0. right. intros y Y T.
 set (P:=dP d) in *. set (x:=valueAt d r u 0) in *.
 pose proof (Cl u y U Y) as D. cbv zeta in D. rewrite H0 in D. fold P x in D. pose proof (lin3e123_tg.BQ_ge y).
 pose proof (proj1 A) as V. pose proof (proj1 (proj2 V)) as L. pose proof (proj1 (proj2 A)) as P4.
 apply lin3e717_paid.end_form.
 - lia.
 - pose proof (plain_digit d r u 0 A U0) as E. fold x in E.
   fold P in P4. change (lin3e38_sz.RegSz P) in L.
   pose proof (Nat.div_mod P 4 ltac:(lia)) as Pq. rewrite P4 in Pq.
   assert (F:(tollL P mod 4=0)%Z) by (unfold tollL;rewrite (lin3e38_sz.UK_R P L);lia). lia.
Qed.

(* A zero final marker leaves two markers on the previous visit.
   Thus only the fee of the final visit needs a separate bound. *)
Lemma through d r i u h v :
 plainRow d r -> lin3e318_three.rapid d -> dlam d=lin3e39_inst.lamT i ->
 lin3f56_lean.clearOK d r u -> 5<=u -> u<v ->
 (forall t,lin3e716_iter.canKeep d r (u+t) (lin3e716_iter.savedCount d r u h t)) ->
 pricesFit d r u h -> (0<wideMarker d r (v-1) \/ lin3exv_edge.spentMark d r (v-1)) ->
 rowGuards d r u h (v-u) /\ pricesFit d r v (lin3e716_iter.savedCount d r u h (v-u)).
Proof.
 intros Pl Rp El Cl U L Keep Fit Last.
 set (t:=v-1-u). replace (v-u) with (S t) by (unfold t;lia).
 replace (v-1) with (u+t) in Last by (unfold t;lia).
 pose proof (fun v=>emitted_tags d r v Pl) as Tags.
 split.
 2: { cbn [lin3e716_iter.savedCount]. replace v with (S (u+t)) at 1 by (unfold t;lia). exact (Tags (u+t)). }
 destruct Last as [Pos|Sp].
 { exact (lin3v13_scan.guards_from d r i u h t (proj1 Pl) El Keep Pos Tags Fit). }
 pose proof (lin3xf5_mark.previous_two d r i (u+t) Pl Rp El ltac:(lia) (proj2 Sp)) as Two.
 intros a A. destruct (Nat.eq_dec a t) as [->|Ne].
 - cbv zeta. split;[exact (spent_fee d r u (u+t) Pl Cl ltac:(lia) ltac:(lia) Sp)|].
   split;[exact (Keep t)|]. clearbody t. destruct t as [|t].
   + split;[rewrite Nat.add_0_r;exact Fit|].
     right. exact (conj eq_refl (lin3e725_visits.first_turn d r _ _ (Keep 0))).
   + cbn [lin3e716_iter.savedCount]. rewrite Nat.add_succ_r in *.
     split;[exact (Tags (u+t))|]. left. left.
     rewrite (lin3x92_cap.marker_gone _ _ _ (proj1 Sp)).
     replace (S (u+t)-1) with (u+t) in Two by lia. exact Two.
 - clearbody t. destruct t as [|t];[lia|]. replace (u+S t-1) with (u+t) in Two by lia.
   exact (lin3v13_scan.guards_from d r i u h t (proj1 Pl) El Keep ltac:(lia) Tags Fit a ltac:(lia)).
Qed.

Definition lastFits d r L :=
 0<wideMarker d r L \/ lin3exv_edge.spentMark d r L.

(* Both root histories have the same scale. Only the initial tags and
   the right to keep each visit depend on how the root was reached. *)
Lemma root_through k r u h v : let d:=lin3e257_measured.lowD k 3 in
 5<=k -> 2*(8*k+64)<=u -> u<v -> plainRow d r ->
 (forall t,lin3e716_iter.canKeep d r (u+t) (lin3e716_iter.savedCount d r u h t)) ->
 pricesFit d r u h -> lastFits d r (v-1) ->
 lin3h97_row.rowOK d r u /\ rowGuards d r u h (v-u) /\
 pricesFit d r v (lin3e716_iter.savedCount d r u h (v-u)).
Proof.
 intros d K Big L Pl Keep Tg Last.
 pose proof (proj2 (lin3e669_origin.bottom_ready k ltac:(lia))) as Rp.
 destruct (lin3h95_scale.root_lean d r k u K eq_refl eq_refl eq_refl Pl Rp Big)
   as (Cl & Paid & Mid & End).
 split.
 - split;[pose proof (proj1 (proj1 (proj2 (proj1 Pl))));lia|].
   exact (conj (lin3e695_base.root_lined k ltac:(lia)) (conj Paid (conj Mid End))).
 - exact (through d r 0 u h v Pl Rp eq_refl Cl ltac:(lia) L Keep Tg Last).
Qed.

Lemma last_bound d r u : 2<=u ->
 (valueAt d r u 0-tollL (dP d)<=64*p4 (dP d))%Z -> lastFits d r u.
Proof.
 intros U Fee. destruct (Z_lt_le_dec (lin3e9_unit.AP (dP d)) (valueAt d r u 0)) as [Spent|Kept].
 - right. exact (conj Spent Fee).
 - left. exact (lin3i43_root.pos_wide d r u U Kept).
Qed.
End lin3xf5_scan.

Module lin3zg_exit.
(* The child reads the older gaps, then the root, for every possible stop. *)
Import lin3b2_rle lin3e20_zone lin3e35_kap lin3e223_place lin3e257_measured lin3e504_hist lin3e659_bound lin3e671_law lin3e714_train lin3e715_saved
 lin3e93_sweep lin3e716_iter lin3e705_end lin3e707_token lin3e699_guard lin3f16_older lin3f17_row lin3x04_pass lin3e221_loop lin3e137_cnt.
Local Notation previousGaps := lin3e712_rest.previousGaps.
Local Opaque lin3e712_rest.previousGaps lastTurn rootDate wideMarker cntA rearAfter p4.
Lemma turns_small n h : turnsLeft (S n) h<=P0K (level n).
Proof.
 pose proof (lin3h96_series.count_smallO false n) as Cs. unfold turnsLeft.
 pose proof (Nat.Div0.div_le_upper_bound (cntA (S n) false-2*h-leftCount (S n)) 2 (P0K (level n))) as D. apply D. lia.
Qed.
(* The child uses head zero in the common row reader. A tight first
   visit can return KV. Every child bottom reader accepts it. *)
Lemma sweep_walk k e u m base :
 let P:=upperP k in let d:=lowD k 3 in let r:=due k 0 in
 7<=k -> rootDate k<=u -> u<=e -> lin3v13_root.ready k u m -> lin3xf5_scan.lastFits d r e ->
 forall (f:bool) w c s,64<=w ->
 w+S (e-u)*(P+3)+m+1+(if f then 1 else 0)<=limit P+wideMarker d r e ->
 rowAt 19 P f w c s ->
 exists obj len e1 y,lin3f79_base.StepOKL s obj len e1 /\ lin3xu3_core.frontX 0 19 P y e1 /\
  y+wideMarker d r e=w+S (e-u)*(P+3)+m+(if f then 1 else 0) /\
  den (rearAfter d r u m (S (e-u)) base) 0inf=obj (den base 0inf).
Proof.
 intros P d r K Cu U (Tg & Keep) Last f w c s Q Lim A.
 assert (Big:2*(8*k+64)<=u).
 { pose proof (proj1 (lin3e717_digits.room_digits k u ((u+1)/2) ltac:(lia) Cu (le_n _))) as Age.
   unfold lin3e717_digits.clearanceExp in Age. pose proof (Nat.div_mod_eq (u+1) 2).
   pose proof (Nat.mod_upper_bound (u+1) 2 ltac:(lia)). lia. }
 destruct (lin3xf5_scan.root_through k r u m (S e) ltac:(lia) Big ltac:(lia)
   (lin3i49_form.plain_root k ltac:(lia)) Keep Tg ltac:(replace (S e-1) with e by lia;exact Last))
   as ((Hr & Ln & Hp & Hm & He) & Gd & _).
 replace (S e-u) with (S (e-u)) in Gd by lia.
 assert (E:savedCount d r u m (S (e-u))=wideMarker d r e) by (cbn [savedCount];f_equal;lia).
 destruct (lin3f80_f26_generic.row_rewind false 19 ltac:(lia) d r u Hr Ln Hp Hm He u m
   (S (e-u)) (le_n _) Gd f w c s Q ltac:(rewrite E;exact Lim) A)
   as (o & l & e1 & y & Path & Rw & Y & D).
 rewrite E in Y. exists o,l,e1,y. split;[exact Path|]. split;[|exact (conj Y (D base))].
 destruct (_ && _)%bool;[right|left];exact Rw.
Qed.
Definition reads k v t cb (base:list run) s0 (I0:side) : Prop :=
 exists e y obj len,lin3f79_base.StepOKL s0 obj len e /\ lin3xu3_core.frontX 0 19 (upperP k) y e /\ v*(PK k+3)+t*(upperP k+3)+cb<=y /\ y<=v*(PK k+3)+t*(upperP k+3)+cb+3+2*P0K k /\ I0=obj (den base 0inf).
Section Walk.
Variables (k e u m v cb:nat) (base:list run).
Local Notation rear := (rearAfter (lowD k 3) (due k 0) u m (S (e-u)) base).
Local Notation P := (upperP k).
Local Notation L := (wideMarker (lowD k 3) (due k 0) e).
Hypotheses (K7:7<=k) (C0:cb<=4*PK k+9) (V4:4<=v \/ PK k<=cb) (Vq:v<=P0K k) (Eq:e<=P0K k) (Ue:u<=e) (Mb:m<=P0K k)
 (Root:rootDate k<=u) (Ready:lin3v13_root.ready k u m) (Last:lin3xf5_scan.lastFits (lowD k 3) (due k 0) e).
Theorem front_walk f c w s0 o1 l1 e0 (I0:side) : lin3f79_base.StepOKL s0 o1 l1 e0 -> rowAt 19 P f w c e0 ->
 v*(PK k+3)+cb+L<=w+(if f then 1 else 0)<=v*(PK k+3)+cb+3+P0K k+L -> I0=o1 (den rear 0inf) -> reads k v (S (e-u)) cb base s0 I0.
Proof.
 intros Run Rw1 Sz I. destruct (large_scale k ltac:(lia)) as (Big & _).
 assert (EK:PK k=2*P0K k+2) by reflexivity. assert (EP:P=4*PK k+8) by (unfold upperP,Pnx;lia). assert (EL:limit P=(4*P+16)*(4*P+16)) by (unfold limit;apply Nat.pow_2_r).
 pose proof (Nat.mul_le_mono_r _ _ (PK k+3) Vq) as M1. pose proof (Nat.mul_le_mono_r (S (e-u)) (P0K k+1) (P+3) ltac:(clear -Eq;lia)) as M2.
 assert (Mu4:66<=v*(PK k+3)+cb) by (destruct V4 as [V|V];[pose proof (Nat.mul_le_mono_r _ _ (PK k+3) V);lia|lia]).
 assert (Sq:P0K k*(PK k+3)=2*(P0K k*P0K k)+5*P0K k) by (rewrite EK;ring).
 assert (Sq2:(P0K k+1)*(P+3)=8*(P0K k*P0K k)+27*P0K k+19) by (rewrite EP,EK;ring).
 assert (Sq3:(4*P+16)*(4*P+16)=1024*(P0K k*P0K k)+5*(1024*P0K k)+80*80) by (rewrite EP,EK;clear;lia).
 rewrite Sq in M1. rewrite Sq2 in M2. rewrite Sq3 in EL.
 destruct (sweep_walk k e u m base K7 Root Ue Ready Last f w c e0 ltac:(clear -Sz Mu4;destruct f;lia) ltac:(rewrite EL;clear -Sz M1 M2 Mb EK C0;destruct f;lia) Rw1) as (o3 & l3 & e1 & y & Path & Rw & Y & I3).
 exists e1,y. do 2 eexists. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run Path)|]. split;[exact Rw|].
 split;[clear -Y Sz;lia|]. split;[clear -Y Sz Mb;lia|]. rewrite I,I3. reflexivity.
Qed.
Theorem exit_walk s0 o1 l1 e0 w c x (I0:side) : (0<L \/ x<>XV) -> lin3f79_base.StepOKL s0 o1 l1 e0 -> exitAt x 18 (p4 P) w c e0 -> (x=XV -> c=3) ->
 v*(PK k+3)+cb+1<=w<=v*(PK k+3)+cb+2+P0K k -> I0=o1 (den (trailRuns (previousGaps k e) rear) 0inf) -> reads k v (S (e-u)) cb base s0 I0.
Proof.
 intros Can Run Mg Cc Sz I. destruct (large_scale k ltac:(lia)) as (Big & _). pose proof (older_count k e K7) as Oc. destruct (saved_gaps k e ((lin3r_rules.le_4_6 _ (PeanoNat.Nat.lt_le_incl _ _ K7)))) as (Len & _). cbv zeta in Len.
 assert (Q2:e/2<=e) by (apply Nat.Div0.div_le_upper_bound;lia). assert (EK:PK k=2*P0K k+2) by reflexivity.
 assert (Lim:w+length (previousGaps k e)<=limit P).
 { assert (EP:P=4*PK k+8) by (unfold upperP,Pnx;lia). unfold limit. rewrite Nat.pow_2_r. pose proof (Nat.mul_le_mono_r _ _ (PK k+3) Vq) as M1. rewrite EP. rewrite EK in *. clear -Sz M1 Oc Q2 Eq C0. lia. }
 destruct (Nat.eq_dec L 0) as [Empty|Nonempty].
 - assert (Nil:previousGaps k e=nil) by (apply length_zero_iff_nil;rewrite Len;exact Empty).
   rewrite Nil in I.
   refine (front_walk (exitF x) c w s0 o1 l1 e0 I0 Run _ _ I).
   + destruct x;try exact (lin3i06_rear.margin_mono 18 19 _ _ _ _ _ _ ltac:(lia) (lin3f27_link.p4_nonneg _) Mg).
     destruct Can;[lia|contradiction].
   + clear - Sz Empty. destruct (exitF x);lia.
 - assert (Lm:0<L) by lia.
   destruct (older_front k e rear x w c e0 K7 ltac:(rewrite Len;exact Lm) ltac:(lia) Lim Cc Mg) as (e1 & o2 & l2 & Run2 & Rw1 & I2). rewrite Len in Rw1.
   refine (front_walk (exitF x) 3 _ s0 _ _ e1 I0 (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run Run2) Rw1 _ _);[clear -Sz Lm;destruct x;cbn [exitF];lia|rewrite I,I2;reflexivity].
Qed.
End Walk.
Lemma exit_c x c : c=3 \/ x=XK /\ c=5 -> x=XV -> c=3.
Proof. intros [->|(-> & _)] E;[reflexivity|discriminate E]. Qed.
Theorem exit_sweep n u m hh cb rear base s0 o1 l1 e0 w c x (I0:side) : let k:=level n in let q:=lastTurn k in
 7<=k -> cb<=4*PK k+9 -> 0<wideMarker (lowD k 3) (due k 0) q -> 4<=turnsLeft (S n) hh -> rootDate k<=u /\ u<q /\ m<=P0K k /\ lin3v13_root.ready k u m ->
 rear=rearAfter (lowD k 3) (due k 0) u m (S (q-u)) base ->
 lin3f79_base.StepOKL s0 o1 l1 e0 -> exitAt x 18 (p4 (upperP k)) w c e0 -> c=3 \/ x=XK /\ c=5 ->
 turnsLeft (S n) hh*(PK k+3)+cb+1<=w<=turnsLeft (S n) hh*(PK k+3)+cb+2+P0K k -> I0=o1 (den (trailRuns (previousGaps k q) rear) 0inf) ->
 reads k (turnsLeft (S n) hh) (S (q-u)) cb base s0 I0.
Proof.
 intros k q K7 C0 Lm U4 (Root & Lt & Mb & Sw) -> Run Mg Cc Sz I.
 exact (exit_walk k q u m _ cb base K7 C0 (or_introl U4) (turns_small n hh) (last_small k) (Nat.lt_le_incl _ _ Lt) Mb Root Sw (or_introl Lm) s0 o1 l1 e0 w c x I0 (or_introl Lm) Run Mg (exit_c x c Cc) Sz I).
Qed.
End lin3zg_exit.
