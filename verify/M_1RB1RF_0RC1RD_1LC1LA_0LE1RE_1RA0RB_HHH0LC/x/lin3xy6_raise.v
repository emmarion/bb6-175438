(* lin3xy6_raise, by hand (stage lin3xy6; the text of lin3ya4_again0.carry_raised with the slot a hypothesis): THE CHILD READS AN UNPAID EVEN ROW WITH ITS DEADLINE RAISED BY ONE, whatever slot it can read (lin3xy6_law.slot0), any row index.
   No level cap, no width, no test. *)
From L3 Require lin3ya4_again0 lin3xy6_law lin3xx7_law lin3xu0_walk.
From L3 Require lin3ya4_lean0 lin3ya2_lean lin3xy0_row lin3xw1_row lin3xs6_z_xf5_read lin3x92_cap lin3x92_scan lin3e695_edge lin3e716_turn lin3x04_lowrow lin3exv_edge lin3xs6_z_f17_row lin3xs6_z_f27_link lin3xs6_z_f80_f26_generic lin3f26_generic lin3xs6_z_f23_read lin3xv4_link lin3ya8_z_xv4_link lin3xv4_visit lin3xv4_state lin3e331_unit lin3e729_slots lin3e766_roll lin3f56_lean lin3e725_tag lin3f27_link lin3f27_fold lin3f34_rows lin3e714_train lin3e716_iter lin3xd7_spent lin3xs6_z_f10_guard lin3f58_keep lin3i49_form lin3e665_align lin3e695_turn lin3w11_size.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone lin3e41_tow lin3e227_upper lin3e570_row lin3e573_order lin3e659_bound lin3xu0_state lin3xv6_kind lin3xv6_link.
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
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation rOK := lin3xs6_z_f10_guard.rOK.
Local Notation frontAt := lin3xs6_z_f27_link.frontAt.
Local Notation rowAt := lin3xs6_z_f17_row.rowAt.
Local Notation row_guards := lin3f26_generic.row_guards.
Section Row.
Variables k j : nat.
Hypothesis K : 7<=k.
Hypothesis J : j+4<=k.
Local Notation d := (rD k j).
Local Notation r := (rR k j).
Local Notation x := (rU k j).
Local Notation m := (rM k j).
Local Notation P := (dP (rD k j)).
Theorem even_raised mg q s S0 f gr Rm : lin3xu0_walk.evenRow d r x m -> gr<=4*P+13 -> Rm<=4*P+13 -> lin3xy6_law.slot0 gr Rm P mg f S0 -> raisedOK k j -> rOK mg -> rOK (mg+1) -> 64<=q -> Z.to_nat (mg-536870912)+(Pnx P+37)<=q+(m-x)*(P+3) -> q+(m-x)*(P+3)+2*m+4*P+13<=limit P -> frontAt mg P FE q s ->
 exists o l e y,lin3f79_base.StepOKL s o l e /\ frontAt (mg+1) (Pnx P) f y e /\ q+(m-x)*(P+3)<=y+1 /\ y<=q+(m-x)*(P+3)+x/2+gr /\
  forall T,den (lin3xx7_law.lawRow k j (S m) S0 T) 0inf=o (den T 0inf).
Proof.
 intros Ev Gr Rmr Rd Rs R0 R1 Q Lo Lim St.
 assert (Q0:x<m /\ 12<=x) by (destruct Ev as (_ & Jm & X12 & _);lia). destruct Q0 as (Lr & X0).
 pose proof (lin3xw1_row.even_half k j K J Lr Ev) as Wx. pose proof (lin3ya2_lean.row_clear k j (S x) K J ltac:(lia) ltac:(lia)) as Cl.
 pose proof (lin3xu0_row.row_plain k j K J) as Pl. pose proof (lin3xu0_row.row_wide k j K J) as Wd. pose proof (lin3xu0_row.row_rapid k j K J) as Rp.
 pose proof (lin3xd7_spent.half_evenS x (proj1 Ev)) as Half.
 destruct (lin3xu0_row.row_ready k j K J Lr) as (V & Li & _ & Du & _ & Mk).
 assert (Mk1:lin3e695_turn.markedFrom d r (S x)) by (intros a i Ha Hi;apply Mk;[lia|rewrite <-Half;exact Hi]).
 assert (Du1:lin3e665_align.durable d r (S x)) by (intros a i Ha Hi;apply Du;[lia|rewrite <-Half;exact Hi]).
 pose proof Ev as (E0 & Jm & X12 & Cap & Tl & Toll & H0 & Last).
 pose proof (proj2 (lin3e695_edge.first_iff d r (S x) V Rp) Toll) as Fi. pose proof (lin3e695_edge.forced_fit d r (S x) Rp Fi) as Fo.
 assert (F0:lin3e725_tag.pricesFit d r (S x) (x/2)) by (rewrite <-Wx;exact (lin3e725_tag.emitted_tags d r x Pl)).
 assert (Gg:forall h1,S x<h1 -> 0<wideMarker d r (h1-1) -> row_guards d r (S x) (x/2) (h1-S x)).
 { intros h1 L1 L2. rewrite <-Half in F0|-*. apply (lin3x04_lowrow.guards_first d r (S x) (h1-S x) Pl Rp F0).
   split;[exists (S j);exact Li|]. split;[exact Du1|]. split;[exact Fi|]. split;[exact Fo|]. split;[exact Mk1|].
   refine (lin3f58_keep.markers_from_last d r (S x) (h1-S x) (S j) V Li (lin3i49_form.retreat_two (S j)) Fo H0 _). intros _. replace (S x+(h1-S x)-1) with (h1-1) by lia. exact L2. }
 destruct (lin3ya4_again0.turns_raised k j K J mg q s X12 Jm Cl (lin3e716_turn.digits_from d r (S j) (S x) V Li Mk1 Fo m ltac:(lia)) (Gg m Jm Last)) as (o1 & l1 & e1 & w & Run1 & M1 & W1 & W2 & D1);[|exact R0|exact Q|lia|exact St|].
 { destruct Rs as [Sv|Sp];[left|right;exact Sp]. split;[exact Sv|]. apply (Gg (S m) ltac:(lia)). replace (S m-1) with m by lia. exact (saved_pos k j m K J ltac:(lia) Sv). }
 pose proof (Nat.Div0.div_le_upper_bound x 2 x ltac:(lia)) as X2. assert (H6:6<=x/2) by (apply Nat.div_le_lower_bound;lia).
 destruct (Rd w e1 ltac:(lia) ltac:(lia) M1) as (o3 & l3 & e3 & Run3 & M3 & D3).
 do 2 eexists. exists e3,(w+gr). split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run3)|]. split;[exact M3|]. split;[lia|]. split;[lia|].
 intro T. unfold lin3xx7_law.lawRow. etransitivity;[exact (D1 _)|]. rewrite D3. reflexivity.
Qed.
End Row.
