(* lin3ya6_gone (stage lin3ya6): THE EXTRA VISIT OF AN UNPAID ROW, marker 0 saved or gone.
     raised_two : row two one date later (occupied root at C = 3 mod 4, contact <= 15 X): marker 0 is saved, or gone with the numbers a gone row needs (lin3xu0_state.raisedOK k 0).
                  lin3ya8_z_xu0_reg.occ_raises asked for a paid row two; its proof used that only for the root's price.  No part of the band is excluded.
     gone_core  : the link of a row over its last date with marker 0 gone, for any slot v and any first date u (lin3ya8_z_xu0_walk.gone_row has the paid slot at the date x);
     even_gone, odd_gone : the unpaid rows (spent slot, bare gap; odd date), first date S x;
     raise_low  : an unpaid row (Odd, Spent, Carry) with Fact, raisedOK and an entry front other than FV has its link one date later.  No test of marker 0.
   Any row j.  Level a variable, no cap. *)
From BusyCoq Require Individual62.
From L3 Require lin3ya8_z_xu0_walk lin3ya8_z_xu0_state lin3ya8_z_xt0_tall lin3xu0_walk lin3xu0_state lin3xu0_row lin3xe2_row lin3xs6_z_xe2_row lin3xe2_num lin3xs6_z_xi2_link lin3xi2_gone lin3exv_edge lin3exv_dates lin3xf5_mark lin3x92_cap lin3x92_scan lin3e716_turn lin3w36_row lin3h97_row lin3h97_scan lin3f26_generic lin3f56_lean lin3f57_rear lin3e725_tag lin3e695_edge lin3e695_turn lin3e665_align lin3v11_tie lin3xd7_spent lin3f34_rows lin3xs6_z_f10_guard lin3i42_link lin3w18_low lin3e93_sweep lin3x05_guard.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e20_zone lin3e38_lvl lin3e41_tow lin3e573_order lin3e659_bound lin3e716_iter lin3e227_upper lin3e570_row lin3f27_link lin3e671_law lin3e668_law lin3e223_place.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate valueAt wideMarker lin3e93_sweep.p4 rowPrice tollL lin3e653_start.horizonX lin3e653_start.horizonY lin3e729_caller.returnFields.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation linkAt := lin3ya8_z_xt0_tall.linkAt.
Local Notation rOK := lin3xs6_z_f10_guard.rOK.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Theorem raised_two k : 7<=k -> rootDate k mod 4=3 -> 16<=rootDate k -> (lin3x05_guard.contact k<=15*4^Z.of_nat (upperP k))%Z -> lin3xu0_state.raisedOK k 0.
Proof.
 intros K M L X. pose proof (lin3xu0_row.row_is k 0 K ltac:(lia)) as R.
 pose proof (lin3exv_dates.extra_root k _ _ K R M ltac:(lia)) as Lk. unfold lin3xu0_state.raisedOK. cbv zeta. change (rM k 0) with (S (finalCall (rootDate k))).
 refine (lin3exv_edge.extra_total k 0 _ _ _ _ K R _ Lk _).
 - unfold finalCall. assert (1<=(rootDate k-12)/4) by (apply Nat.div_le_lower_bound;lia). lia.
 - exact X.
Qed.
Section Row.
Variables (k j:nat).
Hypothesis K : 7<=k.
Hypothesis J : j+4<=k.
Local Notation d := (rD k j).
Local Notation r := (rR k j).
Local Notation x := (rU k j).
Theorem gone_core h1 u v f mg fr : 5<=h1 -> u<h1 -> 0<u -> lin3h97_row.rowOK d r u -> lin3h97_scan.guardsW d r u (u/2) (h1-u) -> lin3e716_iter.savedCount d r u (u/2) (h1-u)=wideMarker d r (h1-1) ->
 lin3f56_lean.clearOK d r u -> lin3e716_turn.digitOK d r h1 -> lin3exv_edge.spentMark d r h1 ->
 lin3i42_link.botOKG (dP d) (FE,3) v -> lin3i42_link.botG (FE,3) v=f -> fr<>FV -> rOK mg -> rOK (mg+1) ->
 linkAt mg (d,r,u,S h1,v) (fr,3) f.
Proof.
 intros H5 U U0 Ok Gd Sv Cl Dg (Ov & C64 & A0 & A1) Bk Bf Nf R0 R1.
 pose proof (lin3xu0_row.row_wide k j K J) as Wd. pose proof (lin3xu0_row.row_plain k j K J) as Pl. pose proof (lin3xu0_row.row_rapid k j K J) as Rp.
 destruct (lin3xi2_gone.ap_room k j d r K (lin3xu0_row.row_is k j K J)) as (Ar & Au).
 assert (Z0:wideMarker d r h1=0) by exact (lin3x92_cap.marker_gone d r h1 Ov).
 assert (Two:1<wideMarker d r (h1-1)) by (apply lin3xf5_mark.marker_two;[apply (Nat.div_le_lower_bound (h1-1) 2 2);lia|lia|lia]).
 pose proof (lin3e725_tag.emitted_tags d r (h1-1) Pl) as Tg. replace (S (h1-1)) with h1 in Tg by lia.
 intros fl lo hi ws Lo Hi Rest. refine (lin3xs6_z_xi2_link.link_gone mg d r u h1 _ (fr,3) fl lo hi ws _ _).
 - unfold lin3xs6_z_xi2_link.rowGuardN. cbv zeta.
   split;[exact R0|]. split;[exact R1|]. split;[lia|]. split;[exact U|]. split;[exact Ok|]. split;[exact Gd|]. split;[rewrite Sv;exact Tg|].
   split;[rewrite Sv;exact Two|]. split;[exact Z0|]. split;[exact Ov|]. split;[exact Dg|]. split.
   { intros T y Hy. refine (lin3x92_scan.zero_fee d r u h1 y Pl Cl ltac:(lia) ltac:(lia) Hy Z0 T _).
     assert (T0:(0<=tollL (dP d))%Z) by (pose proof (proj1 (proj2 (proj2 (proj2 Rp))));pose proof Rp as (_ & _ & _ & W0 & W1 & _);assert (0<4^Z.of_nat (dP d))%Z by (apply Z.pow_pos_nonneg;lia);lia).
     rewrite lin3e93_sweep.p4_eq. lia. }
   split;[reflexivity|]. split;[exact Nf|]. split;[exact (lin3v11_tie.botOK_2 _ _ _ Bk)|]. split;[exact Lo|lia].
 - rewrite (lin3v11_tie.botG_2 _ _ _ Bk),Bf. exact Rest.
Qed.
Theorem even_gone h1 v f mg fr : lin3xu0_walk.evenRow d r x h1 -> x<rM k j -> lin3f56_lean.clearOK d r (S x) -> lin3exv_edge.spentMark d r h1 ->
 lin3i42_link.botOKG (dP d) (FE,3) v -> lin3i42_link.botG (FE,3) v=f -> fr<>FV -> rOK mg -> rOK (mg+1) -> linkAt mg (d,r,S x,S h1,v) (fr,3) f.
Proof.
 intros E Lr Cl Sp Bk Bf Nf R0 R1. destruct (lin3xu0_walk.even_form k j h1 K J Lr E Cl) as (Ok & Gd & _ & Sv).
 destruct (lin3xu0_row.row_ready k j K J Lr) as (V & Li & Rp & _ & _ & Mk). destruct E as (Ev & Jm & X12 & Cap & Tl & Toll & _ & Last).
 assert (Mk1:lin3e695_turn.markedFrom d r (S x)) by (intros a i Ha Hi;apply Mk;[lia|rewrite <-(lin3xd7_spent.half_evenS x Ev);exact Hi]).
 pose proof (lin3e695_edge.forced_fit d r (S x) Rp (proj2 (lin3e695_edge.first_iff d r (S x) V Rp) Toll)) as Fo.
 exact (gone_core h1 (S x) v f mg fr ltac:(lia) Jm ltac:(lia) Ok Gd Sv Cl (lin3e716_turn.digits_from d r (S j) (S x) V Li Mk1 Fo h1 ltac:(lia)) Sp Bk Bf Nf R0 R1).
Qed.
Theorem odd_gone h1 mg fr : lin3xe2_row.ready d r x (S j) -> lin3xe2_row.oddRow d r x h1 -> lin3exv_edge.spentMark d r h1 -> fr<>FV -> rOK mg -> rOK (mg+1) ->
 linkAt mg (d,r,S x,S h1,lin3w36_row.crossOf d r x) (fr,3) (lin3xe2_row.lowFront x,3).
Proof.
 intros G O Sp Nf R0 R1. destruct (lin3xe2_row.low_slot d r x h1 (S j) G O) as (Bk & Bf).
 pose proof (lin3xe2_row.ready_durable d r x h1 (S j) G O) as Du.
 destruct G as (R & A & M & Lm & Rp & Ln & Mk & Hr & X9 & Fu & Cl). destruct O as (Od & Jm & Cap & Ch & Toll & H0 & Last).
 assert (Kp:lin3f57_rear.shortKeep d r (S x) (h1-S x) /\ lin3f26_generic.row_guards d r (S x) (S x/2) (h1-S x) /\
  lin3e716_iter.savedCount d r (S x) (S x/2) (h1-S x)=wideMarker d r (h1-1)) by (eapply lin3w36_row.low_keep;eassumption).
 destruct Kp as ((_ & _ & _ & Fo & Mk1 & _) & Gd & Sv).
 destruct (lin3f56_lean.lean_triple d r (S x) A Rp ltac:(lia) Cl) as (Hp & Hm & He).
 pose proof (lin3xu0_row.row_wide k j K J) as Wd.
 assert (Rk:lin3h97_row.rowOK d r (S x)) by (split;[lia|exact (conj Ln (conj Hp (conj Hm He)))]).
 exact (gone_core h1 (S x) _ _ mg fr ltac:(lia) Jm ltac:(lia) Rk (lin3h97_scan.guards_weak _ _ _ _ _ Gd) Sv Cl (lin3e716_turn.digits_from d r (S j) (S x) (proj1 A) Lm Mk1 Fo h1 ltac:(lia)) Sp Bk Bf Nf R0 R1).
Qed.
Definition lowS (st:lin3xu0_state.rstate) : bool := match st with lin3xu0_state.Odd | lin3xu0_state.Spent | lin3xu0_state.Carry => true | _ => false end.
Theorem raise_low st U fr : lowS st=true -> lin3xu0_state.Fact k j st -> Z.of_nat x=U -> lin3xu0_state.raisedOK k j -> fr<>FV ->
 linkAt (10+Z.of_nat j)%Z (lin3xu0_state.rowV k j true st) (fr,3) (lin3xu0_state.nextS fr U st,3).
Proof.
 intros Ls F V Rs Nf. assert (R0:rOK (10+Z.of_nat j)) by (unfold rOK;lia). assert (R1:rOK (10+Z.of_nat j+1)) by (unfold rOK;lia).
 destruct st;try discriminate Ls;cbn [lin3xu0_state.Fact] in F;cbv zeta in F;unfold lin3xu0_state.rowV,lin3xu0_state.nextS,lin3xu0_state.lim;cbv zeta.
 - destruct F as (G & O). rewrite <-(lin3xe2_num.odd_front _ _ V). destruct Rs as [Sv|Sp].
   + apply lin3ya8_z_xt0_tall.free_link. refine (lin3xs6_z_xe2_row.low_free _ _ _ _ _ G _ _ fr R0 R1).
     destruct O as (Od & Jm & Cap & Tl & Pd & Ma & Mb). refine (conj Od (conj _ (conj Cap (conj Tl (conj Pd (conj Ma _))))));[lia|].
     exact (lin3xu0_state.lim_pos k j true K J ltac:(lia) Mb (fun _=>Sv)).
   + exact (odd_gone (rM k j) _ fr G O Sp Nf R0 R1).
 - destruct F as (E & M4 & Ch). pose proof (proj1 (proj2 (proj2 E))) as X9. assert (Lr:x<rM k j) by (destruct E as (_ & Jm & _);lia).
   pose proof (lin3ya2_lean.row_clear k j (S x) K J ltac:(lia) ltac:(lia)) as Cl. destruct Rs as [Sv|Sp].
   + apply lin3ya8_z_xt0_tall.free_link. refine (lin3ya8_z_xu0_walk.spent_row k j (S (rM k j)) K J Lr _ Cl _ fr M4 R0 R1).
     destruct E as (Ev & Jm & X12 & Cap & Tl & Toll & H0 & Last). refine (conj Ev (conj _ (conj X12 (conj Cap (conj Tl (conj Toll (conj H0 _)))))));[lia|].
     exact (lin3xu0_state.lim_pos k j true K J ltac:(lia) Last (fun _=>Sv)).
   + exact (even_gone (rM k j) _ _ _ fr E Lr Cl Sp (lin3xu0_walk.spent_slot k j (rM k j) K J Lr E M4) eq_refl Nf R0 R1).
 - destruct F as (E & M4 & C5 & Ch). pose proof (proj1 (proj2 (proj2 E))) as X9. assert (Lr:x<rM k j) by (destruct E as (_ & Jm & _);lia).
   pose proof (lin3ya2_lean.row_clear k j (S x) K J ltac:(lia) ltac:(lia)) as Cl. destruct Rs as [Sv|Sp].
   + apply lin3ya8_z_xt0_tall.free_link. refine (lin3ya8_z_xu0_walk.bare_row k j (S (rM k j)) K J Lr _ Cl _ fr M4 C5 R0 R1).
     destruct E as (Ev & Jm & X12 & Cap & Tl & Toll & H0 & Last). refine (conj Ev (conj _ (conj X12 (conj Cap (conj Tl (conj Toll (conj H0 _)))))));[lia|].
     exact (lin3xu0_state.lim_pos k j true K J ltac:(lia) Last (fun _=>Sv)).
   + exact (even_gone (rM k j) _ _ _ fr E Lr Cl Sp (lin3xu0_walk.bare_slot k j (rM k j) K J Lr E M4 C5) eq_refl Nf R0 R1).
Qed.
End Row.
