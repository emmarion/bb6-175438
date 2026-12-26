(* lin3yb1_again (stage lin3yb1, by hand): ONE MORE VISIT OF ROW TWO OF THE LINE (the low root of remainder 3 spends the call row).
   keepRow   : a row that can go on at every later date; visited_keep: then its word one date later is the bumped word (lin3xf3_root.visitedOnce), whatever its kind.
   gone_free, gone_paid : the link of any row over its last date with marker 0 gone, from the guard of the same row one date earlier.
   Any deck; no level, no step bound. *)
From L3 Require lin3e20_zone lin3e27_geo lin3e38_lvl lin3e41_fin lin3e227_upper lin3e318_three lin3e570_row lin3e573_order lin3e579_class lin3e659_bound lin3e664_prefix lin3e695_drop lin3e653_find lin3e714_train lin3e716_iter lin3e716_rear lin3e716_turn lin3e725_tag lin3e729_slots lin3e672_lean lin3e93_sweep lin3e257_budget lin3e565_seed lin3f27_fold lin3f27_link lin3f56_lean lin3h05_origin lin3h15_e504_hist lin3h17_e546_gate lin3h22_values lin3h68_price lin3h68_root lin3h78_wide lin3h97_row lin3h97_scan lin3i38_kept lin3i38_root lin3i42_link lin3i43_cut lin3i43_rows lin3v09_root lin3v11_tie lin3v13_scan lin3x92_cap lin3x92_scan lin3xb1_again lin3xf3_root lin3xf5_mark lin3xg2_row lin3xi2_link lin3xs6_z_xi2_link lin3xs6_z_f10_guard lin3xs6_z_i42_link lin3xs6_z_x12_guard lin3xs6_z_v13_link lin3xt3_lcut lin3xb7_cut lin3xf4_cut lin3w18_low lin3w09_cut lin3xt8_root lin3e735_plain lin3e579_speed lin3x17_row lin3x12_guard lin3ex6u_c_i37_row lin3ex6u_c_i43_cut lin3ex6u_c_x12_guard lin3i37_row lin3i43_lean lin3ya8_z_xt0_tall lin3exv_edge lin3yb1_date lin3yb1_zero lin3yb1_own lin3yb1_root lin3w13_rootg lin3e669_origin lin3e259_index lin3x12_line.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e27_geo lin3e38_lvl lin3e41_tow lin3e227_upper lin3e570_row lin3e573_order lin3e594_prefix lin3e659_bound lin3e664_head lin3e664_prefix lin3e664_solid lin3e695_drop lin3e695_turn lin3e695_edge lin3e716_rear lin3e716_turn lin3e716_iter lin3e766_roll lin3e318_three lin3e39_inst lin3e9_unit lin3e725_tag lin3e223_place.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation linkAt := lin3ya8_z_xt0_tall.linkAt.
Local Notation rOK := lin3xs6_z_f10_guard.rOK.
Local Notation spentMark := lin3exv_edge.spentMark.
Definition keepRow (d:ldat) (r:Z) (u m:nat) : Prop := u<m /\ viable d r /\ rapid d /\ linedUp d /\ (forall a,canKeep d r (u+a) (savedCount d r u (u/2) a)).
Theorem keep_cut d r i h1 q m : lin3xg2_row.cutFit d r i h1 q m -> keepRow d r (thirdDate h1+q) m.
Proof.
 intros ((Hq & Fu) & (Vi & L & Ra & Li & Du) & Hu & Fit & Fo & Mk). split;[exact Hu|]. split;[exact Vi|]. split;[exact Ra|]. split;[exact Li|].
 exact (keep_later d r (thirdDate h1+q) _ i Vi L Ra Du (Nat.Div0.div_le_upper_bound (thirdDate h1+q) 2 (thirdDate h1+q) ltac:(clear;lia)) Fit Fo Mk).
Qed.
Local Transparent lin3e716_iter.rearAfter lin3e716_iter.savedCount.
Theorem visited_keep d r u M v ws X : keepRow d r u M ->
 exists w T,lin3e672_lean.walks (dP d) (rowIn d r M) [] (lin3f27_fold.rowsRuns ((d,r,u,M,v)::ws) X) w T /\ runsZ (dP d) w T=lin3f27_fold.rowsRuns (lin3i38_root.bump ((d,r,u,M,v)::ws)) X.
Proof.
 intros (J & V & A & Ln & Ready). cbn [lin3f27_fold.rowsRuns lin3i38_root.bump]. generalize (lin3f27_fold.rowsRuns ws X). clear X. intro U.
 set (B:=lin3e729_slots.slotRuns (dP d) v U).
 destruct (M-u) as [|a] eqn:Ea;[lia|]. assert (EM:u+a=M-1) by lia.
 destruct (Ready (S a)) as (Mle & Fits & Fc & Digit & Permit).
 replace (u+S a) with M in Mle,Fits,Fc,Digit,Permit by lia. set (h:=savedCount d r u (u/2) (S a)) in *.
 assert (Eh:h=wideMarker d r (M-1)) by (unfold h;cbn [savedCount];rewrite EM;reflexivity).
 set (Q:=rearAfter d r u (u/2) (S a) B) in *.
 assert (OutE:lin3f27_link.rowRuns d r u M v U=trailRuns (passGaps d r M h) Q) by (unfold lin3f27_link.rowRuns,afterPasses;fold B;rewrite Ea;reflexivity).
 assert (I:intact d r M h) by (rewrite Eh;pose proof (proj1 (proj2 (usable d r (M-1) V))) as Us;replace (S (M-1)) with M in Us by lia;exact Us).
 assert (Old:kept d r M h Q [(passGaps d r M h,None,None)] Q) by (split;[exact I|];cbn [runsZ runsA runsB];reflexivity).
 destruct (turn_kept _ _ _ _ _ _ _ V A Ln Permit Old Mle Fits Fc Digit) as (Y & pre & T1 & post & Eq & Act & Out).
 exists post,T1. split.
 - refine (lin3v09_root.walk_tail (dP d) _ [] _ pre Y post T1 _ Act). rewrite <-Eq,OutE. cbn [runsZ runsA runsB]. reflexivity.
 - rewrite (proj2 Out). unfold lin3f27_link.rowRuns,afterPasses. fold B. replace (S M-u) with (S (S a)) by lia. cbn [savedCount rearAfter].
   replace (u+S a) with M by lia. fold h Q. reflexivity.
Qed.
Local Opaque wideMarker valueAt tollL lin3e716_iter.rearAfter lin3e716_iter.savedCount.
(* THE EXTRA VISIT WITH MARKER 0 GONE, from the row's guard one date earlier (deadline h1) *)
Theorem gone_link d r u h1 v f mg fr : plainRow d r -> lin3f56_lean.clearOK d r u -> 5<=h1 -> keepRow d r u h1 -> lin3h97_row.rowOK d r u -> lin3h97_scan.guardsW d r u (u/2) (h1-u) -> pricesFit d r h1 (savedCount d r u (u/2) (h1-u)) ->
 (11*4^Z.of_nat (dP d)<=2*AP (dP d))%Z -> spentMark d r h1 -> lin3i42_link.botOKG (dP d) (FE,3) v -> lin3i42_link.botG (FE,3) v=f -> fr<>FV -> rOK mg -> rOK (mg+1) ->
 linkAt mg (d,r,u,S h1,v) (fr,3) f.
Proof.
 intros Pl Cl H5 (U & Vi & Rp & _ & Kp) Ok Gd Tg Au (Ov & C64 & A0 & A1) Bk Bf Nf R0 R1.
 assert (Z0:wideMarker d r h1=0) by exact (lin3x92_cap.marker_gone d r h1 Ov).
 assert (Two:1<wideMarker d r (h1-1)) by (apply lin3xf5_mark.marker_two;[apply (Nat.div_le_lower_bound (h1-1) 2 2);lia|lia|lia]).
 assert (Sv:savedCount d r u (u/2) (h1-u)=wideMarker d r (h1-1)) by (replace (h1-u) with (S (h1-1-u)) by lia;rewrite lin3i43_root.saved_last;f_equal;lia).
 assert (Dg:lin3e716_turn.digitOK d r h1) by (destruct (Kp (h1-u)) as (_ & _ & _ & D & _);replace (u+(h1-u)) with h1 in D by lia;exact D).
 pose proof (proj1 Ok) as Wd.
 intros fl lo hi ws Lo Hi Rest. refine (lin3xs6_z_xi2_link.link_gone mg d r u h1 _ (fr,3) fl lo hi ws _ _).
 - unfold lin3xs6_z_xi2_link.rowGuardN. cbv zeta.
   split;[exact R0|]. split;[exact R1|]. split;[exact Wd|]. split;[exact U|]. split;[exact Ok|]. split;[exact Gd|]. split;[exact Tg|].
   split;[rewrite Sv;exact Two|]. split;[exact Z0|]. split;[exact Ov|]. split;[exact Dg|]. split.
   { intros T y Hy. refine (lin3x92_scan.zero_fee d r u h1 y Pl Cl ltac:(lia) ltac:(lia) Hy Z0 T _).
     assert (T0:(0<=tollL (dP d))%Z) by (pose proof (proj1 (proj2 (proj2 (proj2 Rp))));pose proof Rp as (_ & _ & _ & W0 & W1 & _);assert (0<4^Z.of_nat (dP d))%Z by (apply Z.pow_pos_nonneg;lia);lia).
     rewrite lin3e93_sweep.p4_eq. lia. }
   split;[reflexivity|]. split;[exact Nf|]. split;[exact (lin3v11_tie.botOK_2 _ _ _ Bk)|]. split;[exact Lo|lia].
 - rewrite (lin3v11_tie.botG_2 _ _ _ Bk),Bf. exact Rest.
Qed.
(* from the free guard (unpaid row) *)
Theorem gone_free d r u h1 v f mg fr : lin3xs6_z_x12_guard.freeG mg d r u h1 v (fr,3) f -> rowGrow d r u h1+4<=lin3e714_train.limit (dP d) ->
 plainRow d r -> lin3f56_lean.clearOK d r u -> 5<=h1 -> keepRow d r u h1 -> (11*4^Z.of_nat (dP d)<=2*AP (dP d))%Z -> spentMark d r h1 -> fr<>FV -> linkAt mg (d,r,u,S h1,v) (fr,3) f.
Proof.
 intros G W Pl Cl H5 Kp Au Sp Nf. pose proof (proj1 Kp) as U.
 destruct (G (Z.to_nat (mg-536870912)+(Pnx (dP d)+39)) 0 (le_n _) W) as (Gu & Fr). unfold lin3xs6_z_i42_link.rowGuardG in Gu. cbv zeta in Gu.
 destruct Gu as (R0 & R1 & _ & Ok & Gd & Tg & _ & _ & Bk & _). unfold lin3i42_link.rowFrontG in Fr.
 replace (h1-u) with (S (h1-1-u)) in Bk,Fr,Ok by lia. cbn [lin3i42_link.midG] in Bk,Fr.
 exact (gone_link d r u h1 v f mg fr Pl Cl H5 Kp (Ok ltac:(lia)) Gd Tg Au Sp Bk Fr Nf R0 R1).
Qed.
(* two markers to spare turn the tall guard's scan into the plain one *)
Theorem scan_plain d r u t : 0<t -> lin3v13_scan.guardsV d r u (u/2) t -> wideMarker d r u+2<=u/2 -> lin3h97_scan.guardsW d r u (u/2) t.
Proof.
 intros T G A a J. specialize (G a J). cbv zeta in G|-*. destruct G as (P & C & F & X). refine (conj P (conj C (conj F _))). destruct X as [X|(E & _)];[exact X|]. subst a. left. rewrite Nat.add_0_r. change (savedCount d r u (u/2) 0) with (u/2). exact A.
Qed.
(* PAID ROW from its tall guard (lin3ya8_z_xt0_tall.tall_guard), two markers to spare *)
Theorem gone_paid k i (d:ldat) W (x:nat->Z) h q h1 mg fr : 7<=k -> dlam d=lamT i -> dkap d=kapT k i -> dP d=PL k (S i) -> lin3x17_row.rowRect d W x (8+4*h+q) (5+2*h) ->
 i<=k -> q<=3 -> rapid d -> linedUp d -> lin3e579_class.compatible d -> S (dh d)<=lin3e579_speed.speed i*(thirdDate h+q-(thirdDate h+q)/2) -> (tollL (dP d)<=rowPrice d (x 0%nat) (thirdDate h+q))%Z -> 5<=h1 ->
 keepRow d (x 0%nat) (thirdDate h+q) h1 -> (valueAt d (x 0%nat) (h1-1)%nat 0%nat<=AP (dP d))%Z -> 2*(8*k+64+8*i)<=thirdDate h+q -> (11*4^Z.of_nat (dP d)<=2*AP (dP d))%Z -> spentMark d (x 0%nat) h1 ->
 wideMarker d (x 0%nat) (thirdDate h+q)+2<=(thirdDate h+q)/2 -> fr<>FV -> rOK mg -> rOK (mg+1) ->
 linkAt mg (d,x 0%nat,thirdDate h+q,S h1,lin3i38_kept.cutFields d (x 0%nat) h q) (fr,3) (lin3x12_guard.cutFront q,3).
Proof.
 intros Hk El Ek Ep R HI Q Ra Lu Co Age Tl H5 Kp Pos Ub Au Sp Ma Nf R0 R1. pose proof (proj1 Kp) as UM. set (u:=thirdDate h+q) in *. set (r:=x 0%nat) in *.
 assert (P4:(dP d mod 4=0)%nat) by (rewrite Ep;apply lin3i43_rows.pl_mod).
 assert (Rs:forall y,((dlam d*y+dkap d) mod 4=3)%Z) by (intro y;rewrite El,Ek;exact (lin3e735_plain.tier_residue k i Hk y)).
 assert (HK:(u/2<=S (5+2*h))%nat).
 { unfold u,lin3e565_seed.thirdDate. apply (Nat.le_trans _ ((0+(6+2*h)*2)/2));[apply Nat.Div0.div_le_mono;clear - Q;lia|]. rewrite Nat.div_add by discriminate. clear. change (0/2)%nat with 0%nat. lia. }
 pose proof (lin3ex6u_c_i37_row.rect_viable d W x _ _ R) as V. assert (Pl:plainRow d r) by exact (conj V (conj P4 Rs)).
 pose proof (lin3i37_row.marked_age d r u i (proj1 V) Co El Age) as Mk.
 pose proof (lin3ex6u_c_i43_cut.rect_prices d W x _ _ R Ra u P4 Rs ltac:(clear - Ub;lia) ltac:(unfold u,lin3e565_seed.thirdDate;clear;lia) HK) as Pf.
 destruct (lin3i43_lean.lean_any d r k i u Hk HI Ep El Ek Pl Ra Ub) as (Cl & HA & HB & HC).
 assert (P128:128<=dP d) by (rewrite Ep;pose proof (proj1 (lin3e38_lvl.regPL k (S i) ltac:(lia))) as F;lia).
 pose proof (lin3ex6u_c_x12_guard.front_cut k i d W x h q Hk El Ek Ep R h1 (fr,3%nat) Q UM) as Fr.
 unfold lin3i42_link.rowFrontG in Fr. fold u r in Fr. replace (h1-u)%nat with (S (h1-u-1)) in Fr by lia. cbn [lin3i42_link.midG] in Fr.
 refine (gone_link d r u h1 _ _ mg fr Pl Cl H5 Kp (conj P128 (conj Lu (conj HA (conj HB HC)))) _ _ Au Sp (lin3ex6u_c_x12_guard.slot_any k i d W x h q Hk El Ek Ep R Q) Fr Nf R0 R1).
 - apply scan_plain;[lia| |exact Ma]. exact (lin3ya8_z_xt0_tall.tall_layers d r i u h1 Pl El Ra Lu Mk Tl Pf ltac:(clear - Ub;lia) UM Pos).
 - exact (lin3ya8_z_xt0_tall.last_tall d r u h1 Pl ltac:(clear - Ub;lia) UM).
Qed.
(* any row of lin3xt3 goes on *)
Theorem keep_one P g d r h m mA u fv : lin3xt3_lcut.oneRow P g d r h m mA (d,r,u,m,fv) -> keepRow d r u m.
Proof.
 intros [C|[C|C]].
 - inversion C as [|P0 g0 d0 r0 l0 h0 h1 m0 mA0 i q ws0 EP Eg Rg Pay C' Hq Fu Vi L Ra Li Du Hu Hm Fit Fo Mk];subst.
   split;[exact Hu|]. split;[exact Vi|]. split;[exact Ra|]. split;[exact Li|].
   exact (keep_later d r (thirdDate h1+q) _ i Vi L Ra Du (Nat.Div0.div_le_upper_bound (thirdDate h1+q) 2 (thirdDate h1+q) ltac:(clear;lia)) Fit Fo Mk).
 - inversion C as [P0 g0 d0 r0 l0 h0 h1 m0 mA0 i q ws0 EP Eg Rg Pay C' Hq Fu Vi L Ra Li Hr Du Du1 Od Hu Hm Cap Lay Fo Mk];subst.
   split;[exact Hu|]. split;[exact Vi|]. split;[exact Ra|]. split;[exact Li|]. set (x:=thirdDate h1+q) in *. assert (X0:1<=x) by (unfold x,lin3e565_seed.thirdDate;clear;lia).
   exact (keep_later d r (S x) _ i Vi L Ra Du1 (Nat.Div0.div_le_upper_bound (S x) 2 (S x) ltac:(clear;lia)) (lin3xb7_cut.fits_low d r x Od Lay) Fo
    (marked_later d r (S x) (proj1 Vi) Hr (lin3w18_low.aligned_next d r x (proj1 Vi) X0 Od Mk))).
 - inversion C as [P0 g0 d0 r0 l0 h0 h1 m0 mA0 i q ws0 EP Eg Rg Pay C' Hq Fu Vi L Ra Li Hr Du Du1 Od Hu Hm Cap Tl Fi Fo Mk];subst.
   split;[exact Hu|]. split;[exact Vi|]. split;[exact Ra|]. split;[exact Li|]. set (x:=thirdDate h1+q) in *.
   exact (keep_later d r (S x) _ i Vi L Ra Du1 (Nat.Div0.div_le_upper_bound (S x) 2 (S x) ltac:(clear;lia)) Fi Fo (lin3xf4_cut.marked_even d r x Od Mk)).
Qed.
Lemma wide_two d r u : 4<=u -> (AP (dP d)<valueAt d r u (u/2-2))%Z -> wideMarker d r u+2<=u/2.
Proof.
 Local Transparent wideMarker.
 intros U H. assert (H2:2<=u/2) by (apply (Nat.div_le_lower_bound u 2 2);lia).
 destruct (lin3e653_find.boundary_spec (fun i=>(valueAt d r u i<=?AP (dP d))%Z) (u/2)) as (_ & _ & G). fold (wideMarker d r u) in G.
 destruct (le_lt_dec (wideMarker d r u+2) (u/2)) as [L|L];[exact L|]. specialize (G (u/2-2) ltac:(lia)). apply Z.leb_le in G. lia.
Qed.
