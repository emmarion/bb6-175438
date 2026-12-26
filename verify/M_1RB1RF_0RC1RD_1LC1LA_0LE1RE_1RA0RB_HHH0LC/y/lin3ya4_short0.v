(* lin3ya4_short0, by hand (stage lin3ya4): THE ROW ONE SHORT OF ITS DEADLINE (date + 1 = deadline) FROM TWO READINGS OF ITS SLOT.
   zeroReadX : lin3xz3_zero.zeroRead with the arrival lin3ya8_z_xu3_core.frontX 0: head digit 0, or KV one cell later (after a turn that leaves no marker behind the pass's last unit).
   oneRead   : lin3xz3_zero.zeroRead with head digit 1 (rowAt true, the front F1) in place of 0.
   shortBody, shortNx : the runs of such a row over a slot S0, and its exit front: f; but f1 when the deadline is its own and the entry front is F1.
   ShortRead k j : WHAT IS ASKED OF THE ROW: a slot S0, the entry's facts of the row (lin3xz1_state.AnyF), its gaps, and the two readings of S0;
   short_plain, short_raised : the child's walks, no layer and one layer;   The turn over a saved marker is lin3ya8_z_xt0_kvis.rewind_f.   short_state : ShortRead -> lin3ya4_list0.ShortState.
   No level cap, no width, no test. *)
From L3 Require lin3ya8_z_xu3_core lin3ya8_z_xt0_kvis lin3w24_tight lin3e675_zero lin3xy4_law lin3w11_size lin3e766_growth lin3e663_drift lin3xe5_cut lin3xd7_spent lin3xs6_z_f80_f26_generic lin3xz1_rows lin3ya4_list0 lin3ya4_up1 lin3xz1_state lin3xz1_walk lin3xz3_zero lin3xs6_z_f17_row lin3xs6_z_f27_link lin3xs6_z_f10_guard lin3xs6_z_xf5_read lin3x92_cap lin3x92_scan lin3xy0_row lin3ya2_lean lin3f56_lean lin3e716_turn lin3e716_iter lin3e725_tag lin3e766_roll lin3e594_prefix lin3e331_unit lin3f79_base lin3f27_link lin3xu0_row lin3xu0_level lin3xy6_rows lin3xy6_walk lin3e93_sweep lin3e714_train.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone lin3e41_tow lin3e227_upper lin3e570_row lin3e573_order lin3e659_bound lin3xu0_state lin3xv6_kind lin3xv6_link.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Local Opaque lin3e93_sweep.p4 valueAt wideMarker tollL lin3e594_prefix.passGaps lin3e729_caller.returnFields rowPrice.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation limit := lin3e714_train.limit.
Local Notation rOK := lin3xs6_z_f10_guard.rOK.
Local Notation rowAt := lin3xs6_z_f17_row.rowAt.
Local Notation frontAt := lin3xs6_z_f27_link.frontAt.
Definition zeroReadX (P:nat) f (S0:list run->list run) mg : Prop := forall w s,Z.to_nat (mg-536870912)+(Pnx P+36)<=w -> w+(4*P+13)<=limit P -> lin3ya8_z_xu3_core.frontX 0 mg P w s ->
 exists o l e y,lin3f79_base.StepOKL s o l e /\ frontAt (mg+1) (Pnx P) f y e /\ w<=y<=w+(4*P+13) /\ forall T,den (S0 T) 0inf=o (den T 0inf).
Lemma zero_of P f S0 mg : zeroReadX P f S0 mg -> lin3xz3_zero.zeroRead P f S0 mg.
Proof. intros A w s Q Lim H. exact (A w s Q Lim (or_introl H)). Qed.
Definition oneRead (P:nat) f (S0:list run->list run) mg : Prop := forall w s,Z.to_nat (mg-536870912)+(Pnx P+36)<=w -> w+(4*P+13)<=limit P -> rowAt mg P true w 3 s ->
 exists o l e y,lin3f79_base.StepOKL s o l e /\ frontAt (mg+1) (Pnx P) f y e /\ w<=y<=w+(4*P+13) /\ forall T,den (S0 T) 0inf=o (den T 0inf).
Definition shortBody k j (S0:list run->list run) (b:bool) (T:list run) : list run := lin3e766_roll.afterPasses (rD k j) (rR k j) (S (rU k j)) (rU k j/2) (lim k j b) (S0 T).
Definition shortNx (f f1:lin3f27_link.front) (b:bool) (fr:lin3f27_link.front) : lin3f27_link.front := if b then f else lin3xz1_walk.edgeF f f1 fr.
Definition ShortRead k j : Prop := exists c S0 f f1,
 lin3xz1_state.AnyF k j c (shortBody k j S0) (shortNx f f1) /\ (c=true -> rU k j mod 4=0) /\
 lin3e725_tag.pricesFit (rD k j) (rR k j) (S (rU k j)) (rU k j/2) /\
 forall mg,rOK mg -> rOK (mg+1) -> zeroReadX (dP (rD k j)) f S0 mg /\ oneRead (dP (rD k j)) f1 S0 mg.
Definition ShortTarget : Prop := forall k j,9<=k -> k mod 4=0 -> 3<=j -> j+5<=k -> S (rU k j)=rM k j -> (price k j<rowToll k j)%Z -> ShortRead k j.
Section Row.
Variables k j : nat.
Hypothesis K : 7<=k.
Hypothesis J5 : j+5<=k.
Let J : j+4<=k := ltac:(lia).
Local Notation d := (rD k j).
Local Notation r := (rR k j).
Local Notation x := (rU k j).
Local Notation m := (rM k j).
Local Notation P := (dP d).
Hypothesis J1 : 1<=j.
Hypothesis Ed : S x=m.
Lemma half_ok : 2*(x/2)<=x /\ 49<=x /\ 6<=x/2.
Proof. pose proof (Nat.Div0.mul_div_le x 2). pose proof (lin3xy4_law.floor_of k j K J5) as U. split;[lia|]. split;[exact U|]. apply Nat.div_le_lower_bound;lia. Qed.
Section Slot.
Variables (S0:list run->list run) (f f1:lin3f27_link.front).
Hypothesis Tg : lin3e725_tag.pricesFit d r (S x) (x/2).
(* NO LAYER: the deadline is its own *)
Theorem short_plain mg fr lo hi : rOK mg -> 64<=lo -> Z.to_nat (mg-536870912)+(Pnx P+37)<=lo -> hi+lin3xy6_rows.room k j false+4<=limit P ->
 lin3xz3_zero.zeroRead P f S0 mg -> oneRead P f1 S0 mg -> lin3xy6_walk.link mg (mg+1) P (Pnx P) fr (lin3xz1_walk.edgeF f f1 fr) lo hi (lin3xy6_rows.room k j false) (shortBody k j S0 false).
Proof.
 intros R0 L64 Lo Hi Z0 O1 q s Q H. pose proof half_ok as (X2 & X49 & X6). pose proof (lin3xu0_row.row_wide k j K J) as Wd. assert (R1:(1<=mg)%Z) by (unfold lin3xs6_z_f10_guard.rOK in R0;lia).
 unfold lin3xy6_rows.room,lin3xu0_level.cost,lin3f27_link.rowGrow in *. rewrite <-Ed in Hi|-*. replace (S x-x) with 1 in * by lia.
 pose proof Tg as (Len & Ga). destruct (lin3xs6_z_f27_link.gaps_front mg P fr _ q s R1 ltac:(lia) Ga ltac:(lia) ltac:(rewrite Len;lia) H) as (e1 & E1 & M1). rewrite Len in M1. pose proof (lin3f27_link.gapAdj_le fr (x/2)) as Adj.
 pose proof (lin3f79_base.vtrainC_okL _ _ _ E1) as Run1.
 assert (Bt:exists o l e y,lin3f79_base.StepOKL e1 o l e /\ frontAt (mg+1) (Pnx P) (lin3xz1_walk.edgeF f f1 fr) y e /\ q+x/2-lin3f27_link.gapAdj fr (x/2)<=y<=q+x/2-lin3f27_link.gapAdj fr (x/2)+(4*P+13) /\ forall T,den (S0 T) 0inf=o (den T 0inf)).
 { destruct (x/2) as [|c];[lia|]. destruct fr;cbn [lin3f27_link.afterGaps lin3f27_link.gapAdj lin3xz1_walk.edgeF] in *.
   all:match type of M1 with frontAt _ _ _ ?w _=>first [exact (O1 w e1 ltac:(lia) ltac:(lia) M1)|exact (Z0 w e1 ltac:(lia) ltac:(lia) M1)] end. }
 destruct Bt as (o2 & l2 & e2 & y & Run2 & M2 & Wy & D2). do 3 eexists. exists y. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run2)|]. split;[exact M2|]. split;[lia|].
 intro T. unfold shortBody,lin3e766_roll.afterPasses. cbn [lim]. rewrite <-Ed. replace (S x-S x) with 0 by lia. cbn [lin3e716_iter.savedCount lin3e716_iter.rearAfter]. rewrite lin3e20_zone.trailRuns_den,lin3e331_unit.markers,D2. reflexivity.
Qed.
(* ONE LAYER: the deadline raised by one, from FE or F1 *)
Theorem short_raised mg fr lo hi : fr<>lin3f27_link.FV -> rOK mg -> rOK (mg+1) -> 64<=lo -> Z.to_nat (mg-536870912)+(Pnx P+37)<=lo -> hi+lin3xy6_rows.room k j true+4<=limit P -> raisedOK k j ->
 zeroReadX P f S0 mg -> lin3xy6_walk.link mg (mg+1) P (Pnx P) fr f lo hi (lin3xy6_rows.room k j true) (shortBody k j S0 true).
Proof.
 intros Nf R0 R2 L64 Lo Hi Rs Z0 q s Q H0. pose proof half_ok as (X2 & X49 & X6). pose proof (lin3xu0_row.row_wide k j K J) as Wd. assert (R1:(1<=mg)%Z) by (unfold lin3xs6_z_f10_guard.rOK in R0;lia).
 destruct (lin3ya4_up1.front_rowAt _ _ _ _ _ Nf H0) as (fb & _ & H).
 pose proof (lin3xu0_row.row_plain k j K J) as Pl. pose proof (lin3xu0_row.row_rapid k j K J) as Rp. pose proof (lin3xu0_row.row_lined k j K J) as Li.
 pose proof (lin3xz1_rows.clear1 k j K J5 J1 Ed) as Cl. pose proof (lin3xz1_rows.digits1 k j K J5 J1 Ed) as Dg.
 destruct (lin3f56_lean.lean_triple d r (S x) Pl Rp ltac:(lia) Cl) as (Hp & Hm & He). assert (L:128<=P) by lia.
 unfold lin3xy6_rows.room,lin3xu0_level.cost,lin3f27_link.rowGrow,raisedOK in *. cbv zeta in Rs. rewrite <-Ed in Hi,Rs|-*. replace (S x-x) with 1 in * by lia.
 destruct Rs as [Sv|Sp].
 - destruct (lin3e725_tag.emitted_tags d r (S x) Pl) as (Len & Ga).
   pose proof (lin3xu0_row.row_ready k j K J ltac:(lia)) as (V & Lm & Rq & Du & _ & Mk).
   pose proof (lin3e766_growth.restart_visits d r (S j) x V Lm Rq Du Mk (lin3xz1_rows.over1 k j K J5 J1 Ed) 0) as Ke. cbn [lin3e716_iter.savedCount] in Ke. rewrite Nat.add_0_r in Ke.
   set (c:=wideMarker d r (S x)) in *. assert (C0:0<c) by (unfold c;apply (saved_pos k j (S x) K J ltac:(lia) Sv)).
   assert (Cx:c<=x/2) by (pose proof Ke as (_ & Ft & _);unfold lin3e675_zero.fitsRow in Ft;cbv zeta in Ft;fold c in Ft;destruct Ft as [Ft|[Ft _]];lia).
   destruct (lin3xs6_z_f27_link.gaps_front mg P (lin3ya4_up1.frontB fb) _ q s R1 L Ga ltac:(lia) ltac:(rewrite Len;lia) (lin3ya4_up1.rowAt_front _ _ _ _ _ H)) as (e1 & E1 & M1). rewrite Len in M1.
   assert (M1':rowAt mg P fb (q+c-0) 3 e1) by (destruct c as [|c0];[lia|];destruct fb;exact M1).
   assert (Sc:lin3e716_iter.savedCount d r (S x) (x/2) 1=c) by (cbn [lin3e716_iter.savedCount];unfold c;f_equal;lia).
   assert (Ly:lin3w24_tight.layersOK d r (S x) (x/2) 0) by (split;[exact C0|];split;[exact Cx|];split;[exact Ke|];split;[exact Tg|];intros a A;lia).
   destruct (lin3ya8_z_xt0_kvis.rewind_f d r (S x) L Li Hp Hm He mg (S x) (x/2) 0 fb (q+c-0) e1 R1 (le_n _) Ly ltac:(lia) ltac:(destruct fb;lia) M1') as (o2 & l2 & e2 & w & Run2 & M2 & Sz & _ & D2). rewrite Sc in Sz.
   destruct (Z0 w e2 ltac:(destruct fb;lia) ltac:(destruct fb;lia) M2) as (o3 & l3 & e3 & y & Run3 & M3 & Wy & D3).
   do 3 eexists. exists y. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ (lin3f79_base.vtrainC_okL _ _ _ E1) (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run2 Run3))|]. split;[exact M3|]. split;[destruct fb;lia|].
   intro T. unfold shortBody,lin3e766_roll.afterPasses. cbn [lim]. rewrite <-Ed. replace (S (S x)-S x) with 1 by lia. rewrite Sc,lin3e20_zone.trailRuns_den,lin3e331_unit.markers,D2,D3. reflexivity.
 - pose proof Sp as (Ov & C64 & _). assert (W0:wideMarker d r (S x)=0) by exact (lin3x92_cap.marker_gone d r (S x) Ov).
   destruct (lin3xs6_z_xf5_read.gone_zeroL d r (S x) mg fb (S x) (x/2) q 3 s R1 L Li Hm He (le_n _) W0 ltac:(lia) Tg Dg ltac:(lia) ltac:(lia) Ov
     (fun T0=>lin3x92_scan.zero_fee d r (S x) (S x) (q+P+1) Pl Cl ltac:(lia) ltac:(lia) ltac:(lia) W0 T0 ltac:(rewrite lin3e93_sweep.p4_eq;pose proof (lin3xy0_row.toll_pos k j K J);assert (0<4^Z.of_nat P)%Z by (apply Z.pow_pos_nonneg;lia);lia)) H) as (o1 & l1 & e1 & Run1 & A1 & D1).
   cbn iota in A1. destruct (Z0 (q+P+3+x/2+(if fb then 1 else 0)) e1 ltac:(destruct fb;lia) ltac:(destruct fb;lia) (or_introl A1)) as (o2 & l2 & e2 & y & Run2 & M2 & Wy & D2).
   do 3 eexists. exists y. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run2)|]. split;[exact M2|]. split;[destruct fb;lia|].
   intro T. unfold shortBody,lin3e766_roll.afterPasses. cbn [lim]. rewrite <-Ed. replace (S (S x)-S x) with 1 by lia. cbn [lin3e716_iter.savedCount lin3e716_iter.rearAfter]. rewrite !Nat.add_0_r,W0. change (lin3e594_prefix.passGaps d r (S (S x)) 0) with (@nil N). cbn [lin3e20_zone.trailRuns]. rewrite D1,D2. reflexivity.
Qed.
End Slot.
Theorem short_state : ShortRead k j -> lin3ya4_list0.ShortState k j.
Proof.
 intros (c & S0 & f & f1 & A & M4 & Tg & Rd). exists (lin3xz1_state.Any c (shortBody k j S0) (shortNx f f1)). split;[exact A|].
 split;[|split;[|exact M4]].
 - intros fr mg lo hi M1 L64 Lo Hi. exists (mg+1)%Z. split;[lia|]. assert (R0:rOK mg) by (unfold lin3xs6_z_f10_guard.rOK;lia). assert (R1:rOK (mg+1)) by (unfold lin3xs6_z_f10_guard.rOK;lia).
   destruct (Rd mg R0 R1) as (Z0 & O1). exact (short_plain S0 f f1 Tg mg fr lo hi R0 L64 ltac:(lia) ltac:(lia) (zero_of _ _ _ _ Z0) O1).
 - intros Rs fr Nf mg lo hi M1 L64 Lo Hi. exists (mg+1)%Z. split;[lia|]. assert (R0:rOK mg) by (unfold lin3xs6_z_f10_guard.rOK;lia). assert (R1:rOK (mg+1)) by (unfold lin3xs6_z_f10_guard.rOK;lia).
   exact (short_raised S0 f Tg mg fr lo hi Nf R0 R1 L64 ltac:(lia) ltac:(lia) Rs (proj1 (Rd mg R0 R1))).
Qed.
End Row.
