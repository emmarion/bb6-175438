(* 4 former files, each a module of its old name. *)
From L3 Require lin3w11_mass.
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import b2_to_s3_walk c5_to_xv5_slot d0_to_e18_cycle e107_to_e472_return e110_to_e766_turn e131_to_f79_base e134_to_i06_rear e137_to_e293_walk e221_to_e308_gate
 e237_to_xx0_contact e270_to_e615_leaf e311_to_e525_entry e318_to_i23_rows e331_to_e709_stage e37_to_e127_toti e38_to_e239_charge e39_to_w48_pow
 e445_to_i49_final e450_to_xw2_fold e478_to_e478_gen e495_to_e498_short e556_to_i44_tape e573_to_e601_four e623_to_w03_size e726_to_xu2_inst e9_to_e16_pi
 exv_to_exv_law f01_to_xw2_walk f57_to_xw7_clock f80_to_xv9_deep.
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
   marker grows by at least 50 between turns. Its neighbour within the same
   turn costs at most four times as much. *)
Lemma previous_two d r u :
 lin3e725_tag.plainRow d r -> lin3e318_three.rapid d -> (50<=dlam d)%Z ->
 (5<=u)%nat -> lin3f27_link.feeBound d r u ->
 (1<wideMarker d r (u-1))%nat.
Proof.
 intros Pl Rp Rate U Fee. unfold lin3f27_link.feeBound in Fee. destruct u as [|u];[lia|]. replace (S u-1)%nat with u by lia.
 pose proof (proj1 (proj1 Pl)) as D. pose proof (proj1 (proj2 (proj1 Pl))) as Sz.
 pose proof (lin3e665_align.aged_mark d r u 0 D (Nat.le_0_l _)) as Age.
 pose proof (lin3e717_cap.mark_across d r u 0 D ltac:(lia)) as Next.
 pose proof (lin3f56_lean.old_value d r u 0 Pl Rp ltac:(lia)) as Old.
 pose proof (Z.mul_le_mono_nonneg_r _ _ (valueAt d r u 0) ltac:(lia) Rate) as Grow.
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
(* Visit m on row two is tied to root visit 4m+11. Only the
   initial account depends on whether the root starts a line. *)
Theorem root_link b k m x' : (4<=k)%nat ->
 vL (lamT 1) (kapT k 1) x'=gainAt (lamT 1) m 0*rootPrice b k ->
 let u:=(4*m+11)%nat in
 let x:=valueAt (lowD k 3) (@lin3h15_e504_hist.due b k 0%nat) u (lin3e259_index.markerAt 2 u) in
 linked k 0 x x' /\ vL (lamT 0) (kapT k 0) x=increase u*lin3h68_root.startMassL b k.
Proof.
 intros K A. unfold increase. cbv zeta. set (t:=(m+3)%nat).
 assert (Mk:lin3e259_index.markerAt 2 (4*m+11)=(2*t)%nat).
 { unfold lin3e259_index.markerAt. rewrite Nat.sub_diag,Nat.add_0_l.
   symmetry. apply (Nat.div_unique (4*m+11+1) 2 (2*t) 0);unfold t;lia. }
 rewrite Mk. replace (4*m+11)%nat with (4*t-1)%nat by (unfold t;lia).
 pose proof (root_mass_at b k (4*t-1) (2*t) K ltac:(unfold t;lia)) as V.
 split;[|exact V]. unfold linked. unfold vL in V,A. rewrite V,A. split.
 - apply Z.mul_nonneg_nonneg;[apply gain_nn,lamT_ge|].
   exact (Z.lt_le_incl _ _ (lin3h68_root.start_positive b k K)).
 - replace m with (t-3)%nat by (unfold t;lia). exact (four_exact (lin3e223_place.upperP k) (lamT 0) (lin3h68_root.startMassL b k)
     t (4*t-1)%nat 2%nat ltac:(unfold t;lia) ltac:(unfold t;lia)).
Qed.
Section Bounds.
Variables (k i:nat) (x x':Z).
Hypothesis K : (5<=k)%nat.
Hypothesis Lk : linked k i x x'.
Local Notation X := (Xk k i).
(* The same width allowance used for the price test bounds both
   offsets in the exact link. Write Y = X'/X for the ratio of widths. *)
Lemma offset j : 0<=8*kapT k j<=(lamT j-1)*Xk k j.
Proof.
 pose proof (lin3i23_rows.small_offset k j ltac:(lia)) as B.
 unfold lin3e305_room.row_scale in B.
 pose proof (lin3e305_room.kap_all k j ltac:(lia)).
 pose proof (Z.mul_le_mono_nonneg_r _ _ (Xk k j) (Z.pow_nonneg 4 _ ltac:(lia)) (lamT_ge j)).
 lia.
Qed.
Lemma price_step :
 let Y:=65536*X^3 in Y*(24*x-X)<=8*x'<=Y*(32*x+4*X).
Proof.
 destruct Lk as (V & Law). rewrite lam_S in Law.
 refine (price_band _ _ _ _ _ _ (lamT_ge i) _ (offset i) _ V Law).
 - apply (Z.pow_le_mono_r 4 0);lia.
 - pose proof (offset (S i)) as T. rewrite lam_S,(size_S k (S i)) in T.
   replace (65536*X^3*X) with (65536*X^4) by ring. exact T.
Qed.

(* A price below the ceiling leaves room for a read. A price above
   one eighth of the width pays the next row at least a quarter. *)
Lemma scaled :
 0<=65536*X^3 /\ 4^Z.of_nat (PL k (S (S i)))=65536*X^3*X.
Proof.
 split;[apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]|].
 rewrite size_S. ring.
Qed.
Theorem next_quarter : 4*x<=X -> x'<=2*4^Z.of_nat (PL k (S (S i))).
Proof.
 intro H. destruct scaled as [Y ->]. pose proof (proj2 price_step).
 pose proof (Z.mul_le_mono_nonneg_l _ _ _ Y H). lia.
Qed.
Theorem next_floor : X<=8*x -> 4^Z.of_nat (PL k (S (S i)))<=4*x'.
Proof.
 intro H. destruct scaled as [Y ->]. pose proof (proj1 price_step).
 pose proof (Z.mul_le_mono_nonneg_l _ _ _ Y H). lia.
Qed.
Theorem next_cap : x<=15*X -> x'<=64*4^Z.of_nat (PL k (S (S i))).
Proof.
 intro H. destruct scaled as [Y ->]. pose proof (proj2 price_step).
 pose proof (Z.mul_le_mono_nonneg_l _ _ _ Y H).
 pose proof (Z.mul_nonneg_nonneg _ _ Y (Z.pow_nonneg 4 (Z.of_nat (PL k (S i))) ltac:(lia))). lia.
Qed.
End Bounds.
Theorem extra_case k i x d r h : (5<=k)%nat -> dP d=PL k (S (S i)) ->
 linked k i x (valueAt d r h 0) -> x<=15*4^Z.of_nat (PL k (S i)) ->
 lin3f27_link.feeBound d r h.
Proof.
 intros K Ep Lk C. unfold lin3f27_link.feeBound. pose proof (next_cap k i x _ K Lk C) as U.
 pose proof (proj2 (lin3e297_threshold.costs_positive _
   (proj1 (lin3e42_fast.regA_PL k (S (S i)) ltac:(lia))))) as Pos.
 rewrite Ep,lin3e93_sweep.p4_eq. clear - U Pos. lia.
Qed.
End lin3exv_edge.

Module lin3xf5_scan.
(* A row with no surviving marker can still be read because its final fee is bounded. *)
Import lin3e41_tow lin3e573_order lin3e659_bound lin3e227_upper lin3e93_sweep lin3e725_tag lin3f80_f26_generic.
Local Opaque wideMarker valueAt lin3e93_sweep.p4.
Lemma low_fee d r u : lin3e318_three.rapid d ->
 (valueAt d r u 0<=lin3e9_unit.AP (dP d))%Z -> lin3f27_link.feeBound d r u.
Proof.
 intros (_ & _ & _ & _ & T & _) Y. unfold lin3f27_link.feeBound.
 pose proof (lin3f27_link.p4_nonneg (dP d)). lia.
Qed.
Lemma visible_fee d r u : lin3e318_three.rapid d ->
 0<wideMarker d r u -> lin3f27_link.feeBound d r u.
Proof.
 intros A H. apply low_fee;[exact A|]. apply Z.nlt_ge. intro E.
 rewrite (lin3x92_cap.marker_gone _ _ _ E) in H. lia.
Qed.

(* The price bound forces at least two markers on the preceding
   visit. Drift puts every earlier boundary at least that far out. *)
Lemma through d r u h v :
 plainRow d r -> lin3e318_three.rapid d -> (50<=dlam d)%Z ->
 lin3e695_drop.linedUp d -> lin3f56_lean.clearOK d r u -> 5<=u -> u<v ->
 (forall t,lin3e716_iter.canKeep d r (u+t) (lin3e716_iter.savedCount d r u h t)) ->
 pricesFit d r u h -> lin3f27_link.feeBound d r (v-1) ->
 lin3h97_row.rowOK d r u /\ rowGuards d r u h (v-u) /\ pricesFit d r v (lin3e716_iter.savedCount d r u h (v-u)).
Proof.
 intros Pl Rp Rate Li Cl U L Keep Fit Last.
 split.
 { split;[pose proof (proj1 (proj1 (proj2 (proj1 Pl))));lia|].
   exact (conj Li (lin3f56_lean.lean_triple d r u Pl Rp ltac:(lia) Cl)). }
 set (t:=v-1-u). replace (v-u) with (S t) by (unfold t;lia).
 replace (v-1) with (u+t) in Last by (unfold t;lia).
 pose proof (proj1 Pl) as V.
 assert (Earlier:forall a b,a<=b ->
     wideMarker d r (u+b)<=wideMarker d r (u+a)-2*(b-a)).
 { intros a b A. pose proof (proj2 (lin3e663_drift.drift d r (u+a) (b-a) V Rp
     (proj1 (proj2 (proj2 (Keep a)))))) as D.
   replace (u+a+(b-a)) with (u+b) in D by lia. exact D. }
 pose proof (lin3xf5_mark.previous_two d r (u+t) Pl Rp Rate ltac:(lia) Last) as Two.
 assert (Prior:forall a,a<t -> 2<=wideMarker d r (u+a)).
 { intros a A. replace (u+t-1) with (u+(t-1)) in Two by lia.
   pose proof (Earlier a (t-1) ltac:(lia)). lia. }
 split.
 2: { cbn [lin3e716_iter.savedCount]. replace v with (S (u+t)) at 1 by (unfold t;lia).
      exact (emitted_tags d r (u+t) Pl). }
 intros a A. cbv zeta. split.
 { destruct (Nat.eq_dec a t) as [->|N];[exact Last|].
   apply visible_fee;[exact Rp|]. pose proof (Prior a ltac:(lia)). lia. }
 split;[exact (Keep a)|]. destruct a as [|a];cbn [lin3e716_iter.savedCount].
 - split;[rewrite Nat.add_0_r;exact Fit|]. right. split;[reflexivity|].
   destruct (proj1 (proj2 (Keep 0))) as [Lt|[Le Pay]];[left;exact Lt|].
   destruct (Nat.lt_ge_cases (wideMarker d r (u+0)) h) as [Lt|Ge];[left;exact Lt|].
   right. split;[cbn [lin3e716_iter.savedCount] in Le;lia|exact Pay].
 - rewrite Nat.add_succ_r. split;[exact (emitted_tags d r (u+a) Pl)|].
   left. left. pose proof (Prior a ltac:(lia)).
   pose proof (Earlier a (S a) ltac:(lia)) as D. rewrite Nat.add_succ_r in D. lia.
Qed.

(* Both root histories have the same scale. Only the initial tags and
   the right to keep each visit depend on how the root was reached. *)
Lemma root_through k r u h v : let d:=lin3e257_measured.lowD k 3 in
 5<=k -> 2*(8*k+64)<=u -> u<v -> plainRow d r ->
 (forall t,lin3e716_iter.canKeep d r (u+t) (lin3e716_iter.savedCount d r u h t)) ->
 pricesFit d r u h -> lin3f27_link.feeBound d r (v-1) ->
 lin3h97_row.rowOK d r u /\ rowGuards d r u h (v-u) /\
 pricesFit d r v (lin3e716_iter.savedCount d r u h (v-u)).
Proof.
 intros d K Big L Pl Keep Tg Last.
 pose proof (proj2 (lin3e669_origin.bottom_ready k ltac:(lia))) as Rp.
 refine (through d r u h v Pl Rp (lin3e669_origin.turn_rate 0) (lin3e695_base.root_lined k ltac:(lia))
   _ ltac:(lia) L Keep Tg Last).
 apply (lin3xw7_clock.clear_from d r k 0 u K ltac:(lia) eq_refl eq_refl eq_refl Pl).
 change (2^0) with 1. rewrite Nat.mul_1_l. apply Nat.div_le_lower_bound;lia.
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
 7<=k -> rootDate k<=u -> u<=e -> lin3v13_root.ready k u m -> lin3f27_link.feeBound d r e ->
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
   (lin3e735_plain.plain_root false k ltac:(lia)) Keep Tg ltac:(replace (S e-1) with e by lia;exact Last))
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
 (Root:rootDate k<=u) (Ready:lin3v13_root.ready k u m) (Last:lin3f27_link.feeBound (lowD k 3) (due k 0) e).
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
 intros Can Run Mg Cc Sz I. destruct (large_scale k ltac:(lia)) as (Big & _).
 assert (Lim:w+L<=limit P).
 { pose proof (lin3v06_grow.wide_le (lowD k 3) (due k 0) e) as Oc.
   pose proof (Nat.mul_le_mono_r _ _ (PK k+3) Vq) as M1.
   clear -Sz M1 Oc Eq C0. pose proof (Nat.Div0.mul_div_le e 2).
   unfold limit,upperP,Pnx,PK in *. rewrite Nat.pow_2_r. lia. }
 destruct (lin3e735_plain.saved_gaps k e ltac:(lia)) as (Len & _). rewrite <-Len in Can,Lim.
 destruct (older_any k e rear x w c e0 K7 Can ltac:(clear -Sz V4 Big;unfold PK in *;lia) Lim Cc Mg)
   as (e1 & o2 & l2 & Run2 & Rw1 & I2).
 rewrite Len in Rw1.
 refine (front_walk (exitF x) _ _ s0 _ _ e1 I0 (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run Run2) Rw1 _ _).
 - clear -Sz. pose proof (lin3f27_link.gapAdj_le x L). destruct (exitF x);lia.
 - rewrite I,I2. reflexivity.
Qed.
End Walk.
End lin3zg_exit.
