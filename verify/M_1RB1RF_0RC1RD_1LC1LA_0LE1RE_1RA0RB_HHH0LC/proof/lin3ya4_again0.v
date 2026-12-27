From L3 Require Import b2_to_e25_far2 e110_to_h08_path e17_to_f74_low e184_to_e227_upper e202_to_i05_turn e259_to_i38_budget e331_pack_to_pack
 e343_to_e695_law e445_to_i49_final e448_to_f23_slots e648_to_x93_return e650_to_xv4_visit e652_to_i37_row e674_to_i47_put e678_to_e716_rear
 e697_to_h22_four e708_to_x04_series e714_to_x04_gap e725_space_to_space e734_to_x03_tape e736_to_x05_slot exv_to_xy0_read exv_to_yb1_paid
 f14_to_v16_word f17_to_h93_rows f56_to_xe5_cut i03_to_zf0_contact i12_to_w12_guards v18_to_xf4_cut v23_to_x04_dec w14_to_xf5_mark xi2_to_xu0_walk
 xs7_to_xw4_visit xv4_to_ya4_high0 xw1_to_ya4_car1 xy6_to_ze2_read.
From L3 Require lin3e93_sweep lin3e9_unit lin3xf5_read lin3e695_turn lin3w11_size.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3e41_tow.
Import lin3b2_rle lin3e20_zone lin3e41_tow lin3e227_upper lin3e570_row lin3e573_order lin3e659_bound lin3xu0_state lin3xv6_kind lin3xv6_link.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 valueAt wideMarker tollL lin3e594_prefix.passGaps lin3e729_caller.returnFields rowPrice.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation FE := lin3f27_link.FE.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation limit := lin3e714_train.limit.
Local Notation rOK := lin3f10_guard.rOK.
Local Notation frontAt := lin3f27_link.frontAt.
Local Notation rowAt := lin3f17_row.rowAt.
Local Notation row_guards := lin3f26_generic.row_guards.
(* The child reads an unpaid leaning row with its deadline raised by one, marker 0 saved or gone at the added date, any row index j.
   turns_raised : the turns from the first date S x to S m, count x/2, no slot: from FE to KE with the exact count. Gone: one turn with nothing saved
   (lin3xf5_read.gone_zeroL), then the old turns. Saved: the old kind of turns, one more. lean_raised : with the slot of a leaning row
   (lin3ya4_lean0.lean_slot). *)
Section Row.
Variables k j : nat.
Hypothesis K : 7<=k.
Hypothesis J : j+4<=k.
Local Notation d := (rD k j).
Local Notation r := (rR k j).
Local Notation x := (rU k j).
Local Notation m := (rM k j).
Local Notation P := (dP (rD k j)).
Theorem turns_raised mg q s : 12<=x -> S x<m -> lin3f56_lean.clearOK d r (S x) -> lin3e716_turn.digitOK d r m -> row_guards d r (S x) (x/2) (m-S x) ->
 ((valueAt d r m 0<=lin3e9_unit.AP P)%Z /\ row_guards d r (S x) (x/2) (S m-S x) \/ lin3exv_edge.spentMark d r m) ->
 rOK mg -> 64<=q -> q+(m-x)*(P+3)+2*m+6<=limit P -> frontAt mg P FE q s ->
 exists o l e w,lin3f79_base.StepOKL s o l e /\ rowAt mg P false w 3 e /\ q+(m-x)*(P+3)+x/2<=w+1 /\ w<=q+(m-x)*(P+3)+x/2 /\
  forall T,den (lin3e766_roll.afterPasses d r (S x) (x/2) (S m) T) 0inf=o (den T 0inf).
Proof.
 intros X12 Jm Cl Dg Gd Two R0 Q Lim H.
 pose proof (lin3xu0_row.row_plain k j (PeanoNat.Nat.lt_le_incl _ _ K) J) as Pl. pose proof (lin3xu0_row.row_wide k j (PeanoNat.Nat.lt_le_incl _ _ K) J) as Wd. pose proof (lin3xu0_row.row_rapid k j (PeanoNat.Nat.lt_le_incl _ _ K) J) as Rp. pose proof (lin3xu0_row.row_lined k j (PeanoNat.Nat.lt_le_incl _ _ K) J) as Li.
 destruct (lin3f56_lean.lean_triple d r (S x) Pl Rp ltac:(clear - X12;lia) Cl) as (Hp & Hm & He). assert (L:128<=P) by lia. assert (R1:(1<=mg)%Z) by (unfold lin3f10_guard.rOK in R0;lia).
 pose proof (Nat.Div0.div_le_upper_bound x 2 x ltac:(lia)) as X2.
 assert (Wm:forall v,wideMarker d r v<=v) by (intro v;pose proof (lin3w11_size.wide_half d r v);pose proof (Nat.Div0.div_le_upper_bound v 2 v ltac:(lia));lia).
 assert (Et:exists a,m-S x=S a /\ m-x=S (S a) /\ S m-S x=S (S a)) by (exists (m-S x-1);lia). destruct Et as (a & E1 & E2 & E3).
 unfold lin3e766_roll.afterPasses. rewrite E1 in Gd. rewrite E2 in *. rewrite E3 in *.
 destruct Two as [(Sv & G2)|Sp].
 - assert (Sc:savedCount d r (S x) (x/2) (S (S a))=wideMarker d r m) by (cbn [lin3e716_iter.savedCount];f_equal;lia). rewrite Sc.
   destruct (lin3e725_tag.emitted_tags d r m Pl) as (Len & Tg). pose proof (Wm m) as W. set (c:=wideMarker d r m) in *.
   assert (C0:0<c) by (unfold c;apply (saved_pos k j m (PeanoNat.Nat.lt_le_incl _ _ K) J ltac:(lia) Sv)).
   destruct (lin3f27_link.gaps_front mg P FE _ q s R1 L Tg Q ltac:(rewrite Len;lia) H) as (e1 & R & M1). rewrite Len in M1. pose proof (lin3f27_link.gapAdj_le FE c) as Adj.
   assert (M1':rowAt mg P false (q+c-lin3f27_link.gapAdj FE c) 3 e1) by (destruct c as [|c0];[lia|exact M1]).
   destruct (lin3f80_f26_generic.row_rewind_c d r (S x) L Li Hp Hm He mg (S x) (x/2) (S (S a)) R1 (le_n _) G2 false (q+c-lin3f27_link.gapAdj FE c) e1 ltac:(clear - Adj C0 Jm Q c;lia) ltac:(rewrite Sc;(clear - Adj E2 Jm Lim Q X12 X2 c;lia)) M1') as (o2 & l2 & e2 & w & Run2 & M2 & Sz & D2).
   rewrite Sc in Sz. do 2 eexists. exists e2,w. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ (lin3f79_base.vtrainC_okL _ _ _ R) Run2)|]. split;[exact M2|]. split;[lia|]. split;[lia|].
   intro T. rewrite lin3e20_zone.trailRuns_den,lin3e331_unit.markers,D2. reflexivity.
 - pose proof (lin3xy0_row.two_before k j (PeanoNat.Nat.lt_le_incl _ _ K) J ltac:(clear - E2 Jm X12;lia) Sp) as Tw. destruct Sp as (Ov & C64 & _).
   assert (W0:wideMarker d r m=0) by exact (lin3x92_cap.marker_gone d r m Ov).
   assert (S0:savedCount d r (S x) (x/2) (S (S a))=0) by (cbn [lin3e716_iter.savedCount];replace (S x+S a) with m by lia;exact W0). rewrite S0.
   assert (S1:savedCount d r (S x) (x/2) (S a)=wideMarker d r (m-1)) by (cbn [lin3e716_iter.savedCount];f_equal;lia).
   pose proof (lin3e725_tag.emitted_tags d r (m-1) Pl) as Tg. replace (S (m-1)) with m in Tg by (clear - E2 Jm X12;lia). pose proof (Wm (m-1)) as W. set (c:=wideMarker d r (m-1)) in *.
   rewrite (Nat.mul_succ_l (S a)) in *.
   destruct (lin3xf5_read.gone_zeroL d r (S x) mg false m c q 3 s R1 L Li Hm He ltac:(clear - Jm;lia) W0 Tw Tg Dg Q ltac:(clear - E2 Jm Lim W Wd X12 c;lia) Ov
    (fun T0=>lin3x92_scan.zero_fee d r (S x) m (q+P+1) Pl Cl ltac:(clear - Jm;lia) ltac:(clear - E2 Jm X12;lia) ltac:(clear - E2 Jm Lim Wd X12;lia) W0 T0 ltac:(rewrite lin3e93_sweep.p4_eq;pose proof (lin3xy0_row.toll_pos k j (PeanoNat.Nat.lt_le_incl _ _ K) J);assert (0<4^Z.of_nat P)%Z by (apply Z.pow_pos_nonneg;(clear - L;lia));(clear - C64 E2 H0 Jm X12;lia))) H) as (o1 & l1 & e1 & Run1 & M1 & D1).
   cbn iota in M1.
   destruct (lin3f80_f26_generic.row_rewind_c d r (S x) L Li Hp Hm He mg (S x) (x/2) (S a) R1 (le_n _) Gd false (q+P+3+c+0) e1 ltac:(lia) ltac:(rewrite S1;lia) M1) as (o2 & l2 & e2 & w & Run2 & M2 & Sz & D2).
   rewrite S1 in Sz. do 2 eexists. exists e2,w. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run2)|]. split;[exact M2|]. split;[(clear - E2 Jm Sz X12 c;lia)|]. split;[(clear - Sz c;lia)|].
   intro T. change (lin3e594_prefix.passGaps d r (S m) 0) with (@nil N). cbn [lin3e20_zone.trailRuns].
   change (lin3e716_iter.rearAfter d r (S x) (x/2) (S (S a)) T) with (lin3e716_rear.putRear d r (S x+S a) (savedCount d r (S x) (x/2) (S a)) (lin3e716_iter.rearAfter d r (S x) (x/2) (S a) T)).
   rewrite S1. replace (S x+S a) with m by lia. rewrite D1,D2. reflexivity.
Qed.
Theorem lean_raised mg q s : lin3xv4_state.LeanF k j -> raisedOK k j -> rOK mg -> rOK (mg+1) -> 64<=q -> Z.to_nat (mg-536870912)+(Pnx P+37)<=q+(m-x)*(P+3) -> q+(m-x)*(P+3)+2*m+4*P+13<=limit P -> frontAt mg P FE q s ->
 exists o l e y,lin3f79_base.StepOKL s o l e /\ frontAt (mg+1) (Pnx P) (lin3xv4_link.leanFront x) y e /\ q+(m-x)*(P+3)<=y+1 /\ y<=q+(m-x)*(P+3)+x/2+4*P+10 /\
  forall T,den (lin3xv4_state.erowB k j true lin3xv4_state.Lean T) 0inf=o (den T 0inf).
Proof.
 intros Lf Rs R0 R1 Q Lo Lim St.
 assert (F2:S x<m /\ 0<wideMarker d r (m-1)) by (clear -Lf;unfold lin3xv4_state.LeanF in Lf;cbv zeta in Lf;tauto). destruct F2 as (Jm & Last).
 pose proof (lin3xv4_state.lean_date k j (PeanoNat.Nat.lt_le_incl _ _ K) J m Lf (le_n _) Last) as H.
 pose proof (lin3xv4_link.band _ _ _ _ _ H) as (By & _).
 pose proof H as (R & Pl & _ & Rd & _ & X12 & _ & _ & Hb & _ & _ & _ & Cl). pose proof (proj1 (proj1 R)) as Big.
 destruct (turns_raised mg q s X12 Jm Cl (lin3xy0_row.digits_at k j (PeanoNat.Nat.lt_le_incl _ _ K) J ltac:(clear - Jm;lia) By) (lin3ya4_lean0.lean_guards d r x m (S j) H)) as (o1 & l1 & e1 & w & Run1 & M1 & W1 & W2 & D1);[|exact R0|exact Q|(clear - Big Jm Lim;lia)|exact St|].
 { destruct Rs as [Sv|Sp];[left|right;exact Sp]. split;[exact Sv|].
   apply (lin3ya4_lean0.lean_guards d r x (S m) (S j)). apply (lin3xv4_state.lean_date k j (PeanoNat.Nat.lt_le_incl _ _ K) J (S m) Lf ltac:(lia)). replace (S m-1) with m by lia. exact (saved_pos k j m (PeanoNat.Nat.lt_le_incl _ _ K) J ltac:(lia) Sv). }
 pose proof (Nat.Div0.div_le_upper_bound x 2 x ltac:(clear - X12;lia)) as X2.
 pose proof (lin3xv4_link.slot_ok d r x m _ H) as Sl. destruct (lin3xv4_link.drop_nums d r x m _ H) as (N3 & N4). cbv zeta in N3,N4.
 unfold lin3xv4_state.erowB,lim,lin3xv4_visit.leanRow,lin3xv4_visit.leanSlot. cbv zeta. destruct (lin3e729_caller.returnFields d r x) as [[[jj G] sa] sb]. destruct Sl as (Gg & Rs' & Ff).
 assert (H6:6<=x/2) by (apply Nat.div_le_lower_bound;(clear - X12;lia)).
 destruct (lin3ya4_lean0.lean_slot P _ (rowPrice d r x) G Big (lin3xv4_link.low_band d r x m _ H) Hb N3 N4 Gg mg sa sb w e1 R0 R1 Rs' ltac:(lia) ltac:(lia) M1) as (o3 & l3 & e & y & Run3 & M3 & Wy & D3).
 do 2 eexists. exists e,y. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run3)|]. split;[rewrite <-Ff;exact M3|]. split;[lia|]. split;[lia|]. intro T. etransitivity;[exact (D1 _)|]. rewrite D3. reflexivity.
Qed.
End Row.
