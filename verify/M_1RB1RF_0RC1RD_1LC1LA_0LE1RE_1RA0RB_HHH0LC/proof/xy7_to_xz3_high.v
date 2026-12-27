(* 3 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import b2_to_e25_far2 e105_to_e107_skel e110_to_h08_path e111_to_e612_bound e12_to_e17_bval e17_to_f74_low e184_to_e227_upper
 e202_to_i05_turn e20_to_ex5_tie e239_to_e506_start e259_to_i38_budget e27_to_xv8_fall e305_to_e311_small e30_to_e40_chk e318_to_e675_turn
 e331_pack_to_pack e343_to_e695_law e39_to_w08_pow e445_to_i49_final e448_to_f23_slots e650_to_xv4_visit e652_to_i37_row e674_to_i47_put
 e678_to_e716_rear e697_to_h22_four e708_to_x04_series e714_to_x04_gap e725_space_to_space e734_to_x03_tape e736_to_x05_slot e766_to_xt2_walk
 e774_to_xf2_cut e84_to_e714_step exi_to_exk_root exv_to_exv_rows exv_to_xy0_read exv_to_yb1_paid f17_to_h93_rows f56_to_xe5_cut i03_to_zf0_contact
 i12_to_w12_guards v18_to_xf4_cut v23_to_x04_dec x11_to_xx1_num xi2_to_xu0_walk xs7_to_xw4_visit xv4_to_ya4_high0 xv7_to_ya4_miss1 xw1_to_ya4_car1
 xx3_to_xz3_train xx3_to_xz4_read xy4_to_xz4_num xy4_to_zh5_dates xy6_to_ze2_read xz1_to_xz1_band xz1_to_xz4_law xz3_adic_to_inst.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation AP := lin3e9_unit.AP.

Module lin3xy7_ap.
(* An odd row priced from AP to 10.66 X, any row index, with date at least 12, date + 1 < deadline <= m and marker 0 alive at m - 1, satisfies
   lin3xv4_link.leanDate. *)
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation dP := lin3e41_tow.dP.
Theorem ap_date k j m : 7<=k -> j+4<=k -> 12<=rU k j -> S (rU k j)<rM k j -> rU k j mod 2=1 ->
 (AP (dP (rD k j))<rowPrice (rD k j) (rR k j) (rU k j))%Z -> (100*rowPrice (rD k j) (rR k j) (rU k j)<=1066*4^Z.of_nat (dP (rD k j)))%Z ->
 rM k j<=m -> 0<wideMarker (rD k j) (rR k j) (m-1) -> lin3xv4_link.leanDate (rD k j) (rR k j) (rU k j) m (S j).
Proof.
 intros K J U12 Jm Od Lo Hi Lm Lm1. pose proof (lin3xu0_row.row_reg k j (PeanoNat.Nat.lt_le_incl _ _ K) J) as Rg. pose proof (proj1 Rg) as Rs0.
 pose proof (lin3h78_wide.ap_form _ Rs0) as Ap. assert (X0:(0<4^Z.of_nat (dP (rD k j)))%Z) by (apply Z.pow_pos_nonneg;lia).
 pose proof (lin3w11_rows.size_pow _ (proj1 Rs0)) as Sp.
 unfold lin3xv4_link.leanDate. cbv zeta.
 split;[exact Rg|]. split;[exact (lin3xu0_row.row_plain k j (PeanoNat.Nat.lt_le_incl _ _ K) J)|]. split;[rewrite (lin3xu0_row.row_kap k j (PeanoNat.Nat.lt_le_incl _ _ K) J);exact (lin3e305_room.kap_all k (S j) ltac:(lia))|].
 split;[intros _;exact (lin3xu0_row.row_ready k j (PeanoNat.Nat.lt_le_incl _ _ K) J ltac:(lia))|]. split;[lia|]. split;[lia|].
 split;[refine (lin3xu0_row.over_quarter k j _ (PeanoNat.Nat.lt_le_incl _ _ K) J _);lia|]. split;[exact Lo|]. split;[exact Hi|]. split;[intro E;exfalso;clear -Od E;lia|]. split;[exact Lm1|].
 split;[intros a A;exact (lin3i12_fee.basic_early _ _ _ _ _ a (lin3xu0_row.row_basic k j (PeanoNat.Nat.lt_le_incl _ _ K) J) A)|]. exact (lin3ya2_lean.row_clear k j (S (rU k j)) (PeanoNat.Nat.lt_le_incl _ _ K) J ltac:(lia) ltac:(lia)).
Qed.
End lin3xy7_ap.

Module lin3xz3_zero.
(* The child walks any unpaid row whose slot it can read, either parity of the date, any price; the slot, the row (d, r) and the row's guards are
   arguments.
   zeroRead : the slot read at head digit 0, exit front f, growth at most 4 P + 13. guards_row : lin3f26_generic.row_guards (the layers behind the first
   date) from lin3v13_scan.guardsV when the price is over AP. zero_walk : the whole row from any front.
   LinkF, RaiseF, ChildF : what the child needs of a law's row: the walk, and the walk with the deadline raised by one (row two under the late root).
   child_from : both from the reading, the guards and the digits. child_even : a law at an even date with price <= AP. *)
Import lin3b2_rle lin3e20_zone lin3e41_tow lin3e42_fast lin3e573_order lin3e659_bound lin3e714_train lin3e93_sweep lin3e714_reserve lin3f10_guard
 lin3e227_upper lin3e570_row.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation frontAt := lin3f27_link.frontAt.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation row_guards := lin3f26_generic.row_guards.
Local Opaque p4 lin3e111_marg.BQ valueAt wideMarker tollL rowPrice lin3e671_law.rootDate lin3e729_caller.returnFields.
Definition zeroRead (P:nat) f (S0:list run->list run) mg : Prop := forall w s,Z.to_nat (mg-536870912)+(Pnx P+36)<=w -> w+(4*P+13)<=limit P -> margin mg (p4 P) KE 0 w 3 s ->
 exists o l e y,lin3f79_base.StepOKL s o l e /\ frontAt (mg+1) (Pnx P) f y e /\ w<=y<=w+(4*P+13) /\ forall T,den (S0 T) 0inf=o (den T 0inf).
Lemma zero_slot0 P f S0 mg gr : gr<=4*P+13 -> lin3xy6_law.slot0 gr (4*P+13) P mg f S0 -> zeroRead P f S0 mg.
Proof. intros Gr A w s Q Lim H. destruct (A w s Q Lim H) as (o & l & e & R & M & D). exists o,l,e,(w+gr). split;[exact R|]. split;[exact M|]. split;[lia|exact D]. Qed.
Section Any.
Variables (d:ldat) (r:Z) (x m:nat).
Local Notation P := (dP d).
Theorem guards_row i : lin3e729_row.readyRow d r i x m -> S x<m -> 12<=x -> (AP P<rowPrice d r x)%Z -> lin3v13_scan.guardsV d r (S x) (x/2) (m-S x) -> row_guards d r (S x) (x/2) (m-S x).
Proof.
 intros Rd Jm X12 By Ly. assert (Hx:x/2<=x) by (apply Nat.Div0.div_le_upper_bound;lia).
 destruct (Rd ltac:(lia)) as (V & L & _). destruct V as (D & _ & Cap & _).
 destruct (lin3e663_drift.reached_bar d r x (x/2) (le_n _) By) as (Fo & Wx).
 pose proof (proj2 (lin3e663_drift.next_bar d r x i D Cap L Fo)) as N1. pose proof (lin3xe5_cut.retreat_two i) as R2.
 assert (H6:6<=x/2) by (apply Nat.div_le_lower_bound;lia).
 intros a Ja. cbv zeta. destruct (Ly a Ja) as (Z0 & Kp & Fi & _). split;[exact Z0|]. split;[|split;[exact Kp|exact Fi]].
 destruct a as [|a];cbn [lin3e716_iter.savedCount].
 - rewrite Nat.add_0_r. lia.
 - destruct (Ly a ltac:(lia)) as (_ & (_ & _ & Fa & _) & _).
   pose proof (proj2 (lin3e663_drift.next_bar d r (S x+a) i D Cap L Fa)) as Dn. rewrite (Nat.add_succ_r (S x) a) in Z0 |- *. lia.
Qed.
Hypothesis Big : 976<=P.
Hypothesis Pl : lin3e725_tag.plainRow d r.
Hypothesis Rp : lin3e318_three.rapid d.
Hypothesis Li : lin3e695_drop.linedUp d.
Hypothesis X12 : 12<=x.
Hypothesis Jm : S x<m.
Hypothesis Last : 0<wideMarker d r (m-1).
Hypothesis Cl : lin3f56_lean.clearOK d r (S x).
Hypothesis Gd : row_guards d r (S x) (x/2) (m-S x).
Theorem zero_walk S0 f mg fr q s : zeroRead P f S0 mg -> rOK mg -> 64<=q -> Z.to_nat (mg-536870912)+(Pnx P+37)<=q+(m-S x)*(P+3) -> q+rowGrow d r x m+4<=limit P -> frontAt mg P fr q s ->
 exists o l e y,lin3f79_base.StepOKL s o l e /\ frontAt (mg+1) (Pnx P) f y e /\ q<=y<=q+rowGrow d r x m /\
  forall T,den (lin3e766_roll.afterPasses d r (S x) (x/2) m (S0 T)) 0inf=o (den T 0inf).
Proof.
 intros Rd R0 Q64 Lo Hi St.
 assert (Hx:x/2<=x) by (apply Nat.Div0.div_le_upper_bound;lia).
 destruct (lin3f56_lean.lean_triple d r (S x) Pl Rp ltac:(clear - X12;lia) Cl) as (Hp & Hm & He).
 pose proof Gd as Gd0. assert (R1':(1<=mg)%Z) by (unfold rOK in R0;lia).
 unfold rowGrow in *. unfold lin3e766_roll.afterPasses.
 assert (Et:exists a,m-S x=S a /\ m-x=S (S a)) by (exists (m-S x-1);lia). destruct Et as (a & Et & Et'). rewrite Et in Gd0. rewrite Et,Et' in *.
 assert (Sa:savedCount d r (S x) (x/2) (S a)=wideMarker d r (m-1)) by (cbn [lin3e716_iter.savedCount];f_equal;lia).
 assert (Sb:savedCount d r x (x/2) (S (S a))=wideMarker d r (m-1)) by (cbn [lin3e716_iter.savedCount];f_equal;lia).
 rewrite Sa. rewrite Sb in *. rewrite (Nat.mul_succ_l (S a)) in Hi|-*. set (pr:=S a*(P+3)) in *.
 pose proof (lin3e725_tag.emitted_tags d r (m-1) Pl) as Tg. replace (S (m-1)) with m in Tg by lia. destruct Tg as [Len Tg].
 pose proof Last as Lst. set (c:=wideMarker d r (m-1)) in *.
 destruct (lin3f27_link.gaps_front mg P fr _ q s R1' ltac:(lia) Tg Q64 ltac:(rewrite Len;lia) St) as (e1 & E1 & M1). rewrite Len in M1. pose proof (lin3f27_link.gapAdj_le fr c) as Adj.
 pose proof (lin3f79_base.vtrainC_okL _ _ _ E1) as Run1.
 set (b:=match fr with lin3f27_link.F1=>true | _=>false end).
 assert (M1':lin3f17_row.rowAt mg P b (q+c-lin3f27_link.gapAdj fr c) 3 e1).
 { unfold b. destruct c as [|c0];[lia|]. unfold lin3f27_link.frontAt in M1. destruct fr;exact M1. }
 destruct (lin3f80_f26_generic.row_rewind_c d r (S x) ltac:(clear - Big;lia) Li Hp Hm He mg (S x) (x/2) (S a) R1' (le_n _) Gd0 b (q+c-lin3f27_link.gapAdj fr c) e1 ltac:(clear - Adj Jm Last Q64 c;lia)
   ltac:(fold pr;rewrite Sa;destruct b;(clear - Big Hi Jm Last Q64 c pr;lia)) M1') as (o2 & l2 & e2 & w & Run2 & M2 & Sz & D2).
 fold pr in Sz. rewrite Sa in Sz. cbn iota in M2,Sz.
 assert (H6:6<=x/2) by (apply Nat.div_le_lower_bound;lia).
 assert (W:q+pr+x/2-1<=w<=q+pr+x/2+1) by (destruct b;(clear - Adj Big H6 Jm Last Q64 Sz c pr;lia)). clear Sz.
 destruct (Rd w e2 ltac:(clear - Big H6 Jm Lo Q64 W pr;lia) ltac:(clear - Big H6 Hi Jm Last Q64 W c pr;lia) M2) as (o3 & l3 & e & y & Run3 & M3 & Wy & D3).
 do 2 eexists. exists e,y. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run2 Run3))|].
 split;[exact M3|]. split;[(clear - Big H6 Jm Last Q64 W Wy c pr;lia)|].
 intro T. rewrite lin3e20_zone.trailRuns_den,lin3e331_unit.markers,D2,D3. reflexivity.
Qed.
End Any.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation lawRow := lin3xx7_law.lawRow.
Definition LinkF k j Sl f : Prop := let P:=dP (rD k j) in let g:=rowGrow (rD k j) (rR k j) (rU k j) (rM k j) in forall mg fr lo hi,rOK mg -> rOK (mg+1) -> 64<=lo ->
 Z.to_nat (mg-536870912)+(Pnx P+37)<=lo+(rM k j-S (rU k j))*(P+3) -> hi+g+4<=limit P -> lin3xy6_walk.link mg (mg+1) P (Pnx P) fr f lo hi g (lawRow k j (rM k j) Sl).
Definition RaiseF k j Sl f : Prop := let P:=dP (rD k j) in let x:=rU k j in let m:=rM k j in lin3xu0_state.raisedOK k j -> forall mg q s,rOK mg -> rOK (mg+1) -> 64<=q ->
 Z.to_nat (mg-536870912)+(Pnx P+37)<=q+(m-x)*(P+3) -> q+(m-x)*(P+3)+2*m+4*P+13<=limit P -> frontAt mg P lin3f27_link.FE q s ->
 exists o l e y,lin3f79_base.StepOKL s o l e /\ frontAt (mg+1) (Pnx P) f y e /\ q+(m-x)*(P+3)<=y+1 /\ y<=q+(m-x)*(P+3)+x/2+(4*P+13) /\ forall T,den (lawRow k j (S m) Sl T) 0inf=o (den T 0inf).
Definition ChildF k j Sl f : Prop := S (rU k j)<rM k j /\ 0<wideMarker (rD k j) (rR k j) (rM k j-1) /\ LinkF k j Sl f /\ RaiseF k j Sl f.
Section Row.
Variables k j : nat.
Hypothesis K : 7<=k.
Hypothesis J : j+4<=k.
Local Notation d := (rD k j).
Local Notation r := (rR k j).
Local Notation x := (rU k j).
Local Notation m := (rM k j).
Local Notation P := (dP (rD k j)).
Definition rowG : Prop := forall h,m<=h -> 0<wideMarker d r (h-1) -> row_guards d r (S x) (x/2) (h-S x).
Theorem child_from Sl f : 12<=x -> S x<m -> 0<wideMarker d r (m-1) -> rowG -> lin3e716_turn.digitOK d r m -> (forall mg,rOK mg -> rOK (mg+1) -> zeroRead P f Sl mg) -> ChildF k j Sl f.
Proof.
 intros X12 Jm Last Gd Dg Rd. pose proof (lin3xu0_row.row_wide k j (PeanoNat.Nat.lt_le_incl _ _ K) J) as Wd. pose proof (lin3ya2_lean.row_clear k j (S x) (PeanoNat.Nat.lt_le_incl _ _ K) J ltac:(lia) ltac:(lia)) as Cl.
 pose proof (lin3xu0_row.row_plain k j (PeanoNat.Nat.lt_le_incl _ _ K) J) as Pl. pose proof (lin3xu0_row.row_rapid k j (PeanoNat.Nat.lt_le_incl _ _ K) J) as Rp. pose proof (proj1 (proj1 (lin3xu0_row.row_reg k j (PeanoNat.Nat.lt_le_incl _ _ K) J))) as Big.
 split;[exact Jm|]. split;[exact Last|]. split.
 - unfold LinkF. cbv zeta. intros mg fr lo hi R0 R1 L64 Lo Hi q s Q St.
   exact (zero_walk d r x m Big Pl Rp (lin3xu0_row.row_lined k j (PeanoNat.Nat.lt_le_incl _ _ K) J) X12 Jm Last Cl (Gd m (le_n _) Last) Sl f mg fr q s (Rd mg R0 R1) R0 ltac:(lia) ltac:(lia) ltac:(lia) St).
 - unfold RaiseF. cbv zeta. intros Rs mg q s R0 R1 Q Lo Lim St.
   destruct (lin3ya4_again0.turns_raised k j K J mg q s X12 Jm Cl Dg (Gd m (le_n _) Last)) as (o1 & l1 & e1 & w & Run1 & M1 & W1 & W2 & D1);[|exact R0|exact Q|(clear - Jm Lim Wd;lia)|exact St|].
   { destruct Rs as [Sv|Sp];[left|right;exact Sp]. split;[exact Sv|]. apply (Gd (S m) ltac:(lia)). replace (S m-1) with m by lia. exact (lin3xu0_state.saved_pos k j m (PeanoNat.Nat.lt_le_incl _ _ K) J ltac:(clear - Jm X12;lia) Sv). }
   pose proof (Nat.Div0.div_le_upper_bound x 2 x ltac:(lia)) as X2. assert (H6:6<=x/2) by (apply Nat.div_le_lower_bound;(clear - X12;lia)).
   destruct (Rd mg R0 R1 w e1 ltac:(lia) ltac:(lia) M1) as (o3 & l3 & e3 & y & Run3 & M3 & Wy & D3).
   do 2 eexists. exists e3,y. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run3)|]. split;[exact M3|]. split;[lia|]. split;[lia|].
   intro T. unfold lin3xx7_law.lawRow. etransitivity;[exact (D1 _)|]. rewrite D3. reflexivity.
Qed.
Theorem child_even Sl f : lin3xu0_walk.evenRow d r x m -> lin3xy6_rows.childRead k j Sl f -> ChildF k j Sl f.
Proof.
 intros Ev Rd0. assert (Q0:x<m /\ 12<=x) by (destruct Ev as (_ & Jm & X12 & _);lia). destruct Q0 as (Lr & X0).
 pose proof (lin3xw1_row.even_half k j K J Lr Ev) as Wx.
 pose proof (lin3xu0_row.row_plain k j (PeanoNat.Nat.lt_le_incl _ _ K) J) as Pl. pose proof (lin3xu0_row.row_rapid k j (PeanoNat.Nat.lt_le_incl _ _ K) J) as Rp.
 pose proof (lin3xd7_spent.half_evenS x (proj1 Ev)) as Half.
 destruct (lin3xu0_row.row_ready k j (PeanoNat.Nat.lt_le_incl _ _ K) J Lr) as (V & Li & _ & Du & _ & Mk).
 assert (Mk1:lin3e695_turn.markedFrom d r (S x)) by (intros a i Ha Hi;apply Mk;[lia|rewrite <-Half;exact Hi]).
 assert (Du1:lin3e665_align.durable d r (S x)) by (intros a i Ha Hi;apply Du;[(clear - Ha;lia)|rewrite <-Half;exact Hi]).
 pose proof Ev as (E0 & Jm & X12 & Cap & Tl & Toll & H0 & Last).
 pose proof (proj2 (lin3e695_edge.first_iff d r (S x) V Rp) Toll) as Fi. pose proof (lin3e695_edge.forced_fit d r (S x) Rp Fi) as Fo.
 assert (F0:lin3e725_tag.pricesFit d r (S x) (x/2)) by (rewrite <-Wx;exact (lin3e725_tag.emitted_tags d r x Pl)).
 apply child_from;[exact X12|exact Jm|exact Last| |exact (lin3e716_turn.digits_from d r (S j) (S x) V Li Mk1 Fo m ltac:(lia))|].
 - intros h1 L1 L2. rewrite <-Half in F0|-*. apply (lin3x04_lowrow.guards_first d r (S x) (h1-S x) Pl Rp F0).
   split;[exists (S j);exact Li|]. split;[exact Du1|]. split;[exact Fi|]. split;[exact Fo|]. split;[exact Mk1|].
   refine (lin3f58_keep.markers_from_last d r (S x) (h1-S x) (S j) V Li (lin3i49_form.retreat_two (S j)) Fo H0 _). intros _. replace (S x+(h1-S x)-1) with (h1-1) by lia. exact L2.
 - intros mg R0 R1. destruct (Rd0 mg R0 R1) as (gr & Gr & Sr). exact (zero_slot0 P f Sl mg gr Gr Sr).
Qed.
End Row.
End lin3xz3_zero.

Module lin3xz3_high.
(* The child on the rows priced between AP and the toll, date + 1 < deadline.
   slot_zeroF : the lean rear read at head digit 0 with a floor f (marks from lin3xz4_read, trains from lin3xz3_train), 8.67 X <= price <= toll - 8 LpN
   f. lean_law : an odd date with a price up to 10.66 X is a row law with a named slot. *)
Import lin3b2_rle lin3e17_val lin3e20_zone lin3e41_tow lin3e573_order lin3e659_bound lin3e105_skel lin3e714_train lin3e93_sweep lin3e714_reserve
 lin3f10_guard lin3e227_upper lin3e525_tick lin3xu0_state lin3xv6_kind.
Local Notation frontL := lin3xv4_read.frontL.
Local Notation zeroRead := lin3xz3_zero.zeroRead.
Local Opaque p4 lin3e111_marg.BQ valueAt wideMarker tollL lin3e570_row.rowPrice lin3e671_law.rootDate lin3e729_caller.returnFields.
Section Slot.
Variables (P f K:nat) (x:Z) (G:N).
Hypothesis Fo : lin3xx3_fit.floorOK P f.
Hypothesis Rg0 : lin3e38_sz.RegSz P.
Hypothesis Big : 976<=P.
Hypothesis Hi : (867*4^Z.of_nat P<=100*x)%Z.
Hypothesis HiF : (x+8*Z.of_N (lin3b1_jump.LpN f)<=tollL P)%Z.
Hypothesis KP : 1<=K<P.
Hypothesis Dk : (0<=lin3e108_end.UKg K-(lin3e108_end.UKg P-x))%Z.
Hypothesis Gg : (p4 (P-10)<=Z.of_N G-4*(tollL P-x)-12<=64*p4 (Pnx P))%Z.
Theorem slot_zeroF mg a b : rOK mg -> rOK (mg+1) -> lin3xv4_read.slotRead P G a b -> zeroRead P (frontL b) (fun T=>trailRuns [sixGap P] (lin3xt2_walk.leanRearG P x G K a b T)) mg.
Proof.
 intros R0 R1 W q s Q Lim H.
 destruct (lin3xz4_read.tail_ok P f K x G Fo Rg0 Big Hi HiF KP Dk) as (Fl & Ll & Lr).
 pose proof (lin3xz4_read.rest_low P f K x G Fo Big KP Gg) as Rf. pose proof (lin3xz4_read.rest_res P f K x G Big KP Gg) as Rr.
 set (g:=Z.to_N (Z.of_N G-4*(tollL P-x)-12)) in *.
 assert (F2:2*f<=P) by (destruct Fo as (_ & _ & F2 & _);pose proof (Nat.Div0.mul_div_le P 2);(clear - F2 H0 KP;lia)).
 assert (Hh:(p4 f<=p4 P)%Z) by (apply lin3x11_debris.p4_mono;lia).
 destruct (lin3xz3_train.first_train 0 P f ltac:(clear;lia) Fo K _ _ g mg q s Fl ltac:(intro b0;cbn [lin3exi_bottom.endRes];apply Lr) ltac:(clear - Big KP;lia) ltac:(cbn [length];rewrite Ll;(clear - Big KP;lia)) Rf R0 R1 Q ltac:(clear - Lim;lia) (or_introl H)) as (o & l & e & Run & Mg & D).
 cbn [length] in Mg. rewrite Ll,Rr in Mg. replace (q+(S (P-K+1)+K+3)) with (q+P+5) in Mg by lia.
 assert (Sh:forall T,trailRuns [sixGap P] (lin3xt2_walk.leanRearG P x G K a b T)=trailRuns (sixGap P::lin3xt2_read.tailGs P K x) (runsA K (Some g) (runsA P a (runsB P b T)))) by reflexivity.
 destruct a as [y|];cbn [lin3xv4_read.slotRead] in W.
 - destruct W as (Rg & Yr & Wb). rewrite Rg in Mg.
   destruct (lin3xz3_train.next_train 0 P f ltac:(clear;lia) Fo P y (mg+1) (q+P+5) e ltac:(clear - Big F2 KP;lia) ltac:(unfold lin3xx3_fit.fitF;(clear - Hh KP Rf Yr g;lia)) R1 ltac:(clear - Big KP Q;lia) ltac:(clear - Big KP Lim;lia) Mg) as (o2 & l2 & e2 & Run2 & M2 & D2).
   destruct (lin3ya4_lean0.word_zero P K G Big KP mg b (rN y) (q+P+5+P+2) e2 R1 Wb ltac:(clear - Big KP Q;lia) ltac:(clear - Lim;lia) M2) as (o3 & l3 & e3 & y3 & Run3 & M3 & W3 & D3).
   do 2 eexists. exists e3,y3. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run2 Run3))|]. split;[exact M3|]. split;[(clear - Big KP W3;lia)|].
   intro T. rewrite Sh,D,D2,D3. reflexivity.
 - destruct (lin3ya4_lean0.word_zero P K G Big KP mg b (rN G) (q+P+5) e R1 W ltac:(clear - Big KP Q;lia) ltac:(clear - Big KP Lim;lia) Mg) as (o3 & l3 & e3 & y3 & Run3 & M3 & W3 & D3).
   do 2 eexists. exists e3,y3. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run Run3)|]. split;[exact M3|]. split;[lia|].
   intro T. rewrite Sh,D. cbn [runsA]. rewrite D3. reflexivity.
Qed.
End Slot.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Section Row.
Variables k j : nat.
Hypothesis K : 7<=k.
Hypothesis J5 : j+5<=k.
Let J : j+4<=k := ltac:(lia).
Local Notation d := (rD k j).
Local Notation r := (rR k j).
Local Notation u := (rU k j).
Local Notation m := (rM k j).
Local Notation P := (dP (rD k j)).
Local Notation y := (price k j).
Local Notation X := (4^Z.of_nat (dP (rD k j)))%Z.
Hypothesis Jm : S u<m.
Hypothesis Last : 0<wideMarker d r (m-1).
Hypothesis Lo : (AP P<y)%Z.
Hypothesis Hi : (y<tollL P)%Z.
Local Notation leanS := (lin3xv4_visit.leanSlot d y (lin3e729_caller.returnFields d r u)).
Lemma ready h : lin3e729_row.readyRow d r (S j) u h. Proof. intros _. exact (lin3xu0_row.row_ready k j (PeanoNat.Nat.lt_le_incl _ _ K) J ltac:(lia)). Qed.
Lemma floor49 : 49<=u. Proof. exact (lin3xy4_law.floor_of k j (PeanoNat.Nat.lt_le_incl _ _ K) J5). Qed.
Lemma digits : lin3e716_turn.digitOK d r m. Proof. exact (lin3xy0_row.digits_at k j (PeanoNat.Nat.lt_le_incl _ _ K) J ltac:(lia) Lo). Qed.
(* lin3xy4_law.law_lean with its slot named: the visit, the walk to a raised deadline (alive or gone) *)
Theorem lean_law : u mod 2=1 -> (100*y<=1066*X)%Z -> lin3xx7_law.LawF k j leanS (lin3xv4_link.leanFront u).
Proof.
 intros Od Hb. pose proof floor49 as U. pose proof (fun h Lh L1=>lin3xy7_ap.ap_date k j h K J ltac:(lia) Jm Od Lo Hb Lh L1) as Date.
 pose proof (Date m (le_n _) Last) as H. pose proof (lin3xv4_link.band _ _ _ _ _ H) as Bd. destruct (lin3xv6_link.rok j) as (R0 & R1).
 split;[exact Jm|]. split;[lia|]. split;[exact Hi|]. split.
 - intros A R z c Fl Wk St Rt. pose proof H as (_ & _ & _ & Rdy & _ & _ & Q & _).
   exact (lin3xv4_visit.lean_visit A d r (S j) u m R z c Fl Wk ltac:(clear - Jm;lia) Rdy Q Bd (lin3xv4_link.even_over _ _ _ _ _ H) ltac:(clear - U;lia) St Rt).
 - intros b fr lo hi Rs Q1 Q2. destruct b;[|exact (lin3xv4_link.lean_walk d r u m (S j) H _ fr lo hi R0 R1 Q1 Q2)].
   destruct (Rs eq_refl) as ([Zr|Gn] & Nf).
   + assert (L1:0<wideMarker d r (S m-1)) by (replace (S m-1) with m by lia;exact (saved_pos k j m (PeanoNat.Nat.lt_le_incl _ _ K) J ltac:(lia) Zr)).
     exact (lin3xv4_link.lean_walk d r u (S m) (S j) (Date (S m) ltac:(lia) L1) _ fr lo hi R0 R1 Q1 Q2).
   + exact (lin3xy0_link.lean_gone d r u m (S j) H Gn (lin3xy0_row.two_before k j (PeanoNat.Nat.lt_le_incl _ _ K) J ltac:(lia) Gn) digits _ fr lo hi R0 R1 Nf Q1 Q2).
Qed.
Lemma lean_three : u mod 4=3 -> lin3xv4_link.leanFront u=lin3f27_link.F1.
Proof. intro M. unfold lin3xv4_link.leanFront. rewrite M. reflexivity. Qed.
End Row.
End lin3xz3_high.
