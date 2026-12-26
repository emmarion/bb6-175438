(* lin3xz3_zero, by hand (stage lin3xz3): THE CHILD WALKS ANY UNPAID ROW WHOSE SLOT IT CAN READ, either parity of the date, any price; the slot, the row (d, r) and the row's guards are arguments.
   zeroRead  : the slot read at head digit 0, exit front f, growth at most 4 P + 13 (lin3xy6_law.slot0 with the exit place a variable: zero_slot0).
   guards_row : lin3f26_generic.row_guards (the layers behind the first date) from lin3v13_scan.guardsV when the price is over AP.
   zero_walk : the whole row from any front (the text of lin3ya4_lean0.lean_read with the slot a premise; lin3xy6_walk.law_link and lean_read are cases).
   LinkF, RaiseF, ChildF : what the child needs of a law's row: the walk, and the walk with the deadline raised by one (row two under the late root).   child_from : both from the reading, the guards and the digits.
   child_even : the rows the child had (lin3xy6_rows.GoodK, a law at an even date with price <= AP).
   No level cap, no width, no test. *)
From L3 Require lin3xy6_walk lin3xy6_raise lin3xy6_law lin3xy6_rows lin3xx7_law lin3ya4_again0 lin3ya4_lean0 lin3xy4_law lin3f26_generic lin3xs6_z_f80_f26_generic lin3xs6_z_f17_row lin3xs6_z_f27_link lin3f27_link lin3e663_drift lin3xe5_cut lin3e725_tag lin3e716_iter lin3e716_turn lin3f56_lean lin3e766_roll lin3e331_unit lin3f79_base lin3v13_scan lin3e729_row lin3xu0_row lin3xu0_walk lin3xu0_state lin3ya2_lean lin3x04_lowrow lin3f58_keep lin3i49_form lin3e665_align lin3e695_edge lin3e695_drop lin3e695_turn lin3e318_three lin3xd7_spent lin3xw1_row.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone lin3e41_tow lin3e42_fast lin3e573_order lin3e659_bound lin3e714_train lin3e93_sweep lin3xs6_z_e714_reserve lin3xs6_z_f10_guard lin3e227_upper lin3e570_row.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 lin3e111_marg.BQ valueAt wideMarker tollL rowPrice lin3e671_law.rootDate lin3e729_caller.returnFields.
Local Notation AP := lin3e9_unit.AP.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation frontAt := lin3xs6_z_f27_link.frontAt.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation row_guards := lin3f26_generic.row_guards.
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
 destruct (lin3f56_lean.lean_triple d r (S x) Pl Rp ltac:(lia) Cl) as (Hp & Hm & He).
 pose proof Gd as Gd0. assert (R1':(1<=mg)%Z) by (unfold rOK in R0;lia).
 unfold rowGrow in *. unfold lin3e766_roll.afterPasses.
 assert (Et:exists a,m-S x=S a /\ m-x=S (S a)) by (exists (m-S x-1);lia). destruct Et as (a & Et & Et'). rewrite Et in Gd0. rewrite Et,Et' in *.
 assert (Sa:savedCount d r (S x) (x/2) (S a)=wideMarker d r (m-1)) by (cbn [lin3e716_iter.savedCount];f_equal;lia).
 assert (Sb:savedCount d r x (x/2) (S (S a))=wideMarker d r (m-1)) by (cbn [lin3e716_iter.savedCount];f_equal;lia).
 rewrite Sa. rewrite Sb in *. rewrite (Nat.mul_succ_l (S a)) in Hi|-*. set (pr:=S a*(P+3)) in *.
 pose proof (lin3e725_tag.emitted_tags d r (m-1) Pl) as Tg. replace (S (m-1)) with m in Tg by lia. destruct Tg as [Len Tg].
 pose proof Last as Lst. set (c:=wideMarker d r (m-1)) in *.
 destruct (lin3xs6_z_f27_link.gaps_front mg P fr _ q s R1' ltac:(lia) Tg Q64 ltac:(rewrite Len;lia) St) as (e1 & E1 & M1). rewrite Len in M1. pose proof (lin3f27_link.gapAdj_le fr c) as Adj.
 pose proof (lin3f79_base.vtrainC_okL _ _ _ E1) as Run1.
 set (b:=match fr with lin3f27_link.F1=>true | _=>false end).
 assert (M1':lin3xs6_z_f17_row.rowAt mg P b (q+c-lin3f27_link.gapAdj fr c) 3 e1).
 { unfold b. destruct c as [|c0];[lia|]. unfold lin3xs6_z_f27_link.frontAt in M1. destruct fr;exact M1. }
 destruct (lin3xs6_z_f80_f26_generic.row_rewind_c d r (S x) ltac:(lia) Li Hp Hm He mg (S x) (x/2) (S a) R1' (le_n _) Gd0 b (q+c-lin3f27_link.gapAdj fr c) e1 ltac:(lia)
   ltac:(fold pr;rewrite Sa;destruct b;lia) M1') as (o2 & l2 & e2 & w & Run2 & M2 & Sz & D2).
 fold pr in Sz. rewrite Sa in Sz. cbn iota in M2,Sz.
 assert (H6:6<=x/2) by (apply Nat.div_le_lower_bound;lia).
 assert (W:q+pr+x/2-1<=w<=q+pr+x/2+1) by (destruct b;lia). clear Sz.
 destruct (Rd w e2 ltac:(lia) ltac:(lia) M2) as (o3 & l3 & e & y & Run3 & M3 & Wy & D3).
 do 2 eexists. exists e,y. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run2 Run3))|].
 split;[exact M3|]. split;[lia|].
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
 intros X12 Jm Last Gd Dg Rd. pose proof (lin3xu0_row.row_wide k j K J) as Wd. pose proof (lin3ya2_lean.row_clear k j (S x) K J ltac:(lia) ltac:(lia)) as Cl.
 pose proof (lin3xu0_row.row_plain k j K J) as Pl. pose proof (lin3xu0_row.row_rapid k j K J) as Rp. pose proof (proj1 (proj1 (lin3xu0_row.row_reg k j K J))) as Big.
 split;[exact Jm|]. split;[exact Last|]. split.
 - unfold LinkF. cbv zeta. intros mg fr lo hi R0 R1 L64 Lo Hi q s Q St.
   exact (zero_walk d r x m Big Pl Rp (lin3xu0_row.row_lined k j K J) X12 Jm Last Cl (Gd m (le_n _) Last) Sl f mg fr q s (Rd mg R0 R1) R0 ltac:(lia) ltac:(lia) ltac:(lia) St).
 - unfold RaiseF. cbv zeta. intros Rs mg q s R0 R1 Q Lo Lim St.
   destruct (lin3ya4_again0.turns_raised k j K J mg q s X12 Jm Cl Dg (Gd m (le_n _) Last)) as (o1 & l1 & e1 & w & Run1 & M1 & W1 & W2 & D1);[|exact R0|exact Q|lia|exact St|].
   { destruct Rs as [Sv|Sp];[left|right;exact Sp]. split;[exact Sv|]. apply (Gd (S m) ltac:(lia)). replace (S m-1) with m by lia. exact (lin3xu0_state.saved_pos k j m K J ltac:(lia) Sv). }
   pose proof (Nat.Div0.div_le_upper_bound x 2 x ltac:(lia)) as X2. assert (H6:6<=x/2) by (apply Nat.div_le_lower_bound;lia).
   destruct (Rd mg R0 R1 w e1 ltac:(lia) ltac:(lia) M1) as (o3 & l3 & e3 & y & Run3 & M3 & Wy & D3).
   do 2 eexists. exists e3,y. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run3)|]. split;[exact M3|]. split;[lia|]. split;[lia|].
   intro T. unfold lin3xx7_law.lawRow. etransitivity;[exact (D1 _)|]. rewrite D3. reflexivity.
Qed.
Theorem child_even Sl f : lin3xu0_walk.evenRow d r x m -> lin3xy6_rows.childRead k j Sl f -> ChildF k j Sl f.
Proof.
 intros Ev Rd0. assert (Q0:x<m /\ 12<=x) by (destruct Ev as (_ & Jm & X12 & _);lia). destruct Q0 as (Lr & X0).
 pose proof (lin3xw1_row.even_half k j K J Lr Ev) as Wx.
 pose proof (lin3xu0_row.row_plain k j K J) as Pl. pose proof (lin3xu0_row.row_rapid k j K J) as Rp.
 pose proof (lin3xd7_spent.half_evenS x (proj1 Ev)) as Half.
 destruct (lin3xu0_row.row_ready k j K J Lr) as (V & Li & _ & Du & _ & Mk).
 assert (Mk1:lin3e695_turn.markedFrom d r (S x)) by (intros a i Ha Hi;apply Mk;[lia|rewrite <-Half;exact Hi]).
 assert (Du1:lin3e665_align.durable d r (S x)) by (intros a i Ha Hi;apply Du;[lia|rewrite <-Half;exact Hi]).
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
