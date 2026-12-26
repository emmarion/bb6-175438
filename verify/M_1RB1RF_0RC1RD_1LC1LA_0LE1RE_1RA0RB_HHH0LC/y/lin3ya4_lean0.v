(* lin3ya4_lean0, by hand (stage lin3ya4): THE CHILD'S READING OF A LEANING ROW (price between AP and the toll; lin3xv4_visit.leanRow, lin3xv4_link.leanDate), any row, either parity of its date.
   lean_guards : behind the first date every layer keeps two markers less than the one before (lin3f26_generic.row_guards): strict also at the first layer, because the price is above AP at the row's date.
   lean_slot   : the slot (the fallen word, the bare gap, the fee, the older word) at head digit 0; growth at most 4 P + 10.
   lean_read   : the whole row, from any front; exit lin3xv4_link.leanFront x (FV at dates 1, 2 mod 4, F1 at dates 3, 0); margin up by one.
   The line's text is lin3ya8_z_xv4_link.lean_walk (register StepM); this is the register StepOKL.   No route, no level cap; no level, no step bound. *)
From L3 Require lin3ya4_miss1 lin3xt2_read lin3xv4_read lin3ya8_z_xv4_read lin3xv4_link lin3ya8_z_xv4_link lin3xv4_visit lin3f26_generic lin3xs6_z_f80_f26_generic lin3xs6_z_f17_row lin3xs6_z_f27_link lin3f27_link lin3e663_drift lin3xe5_cut lin3e725_tag lin3e716_iter lin3f56_lean lin3e766_roll lin3e331_unit lin3e729_caller lin3xv7_read lin3xv9_read lin3x11_debris lin3exi_bottom lin3f79_base lin3e108_end lin3e570_row.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e17_val lin3e20_zone lin3e41_tow lin3e573_order lin3e659_bound lin3e105_skel lin3e714_train lin3e93_sweep lin3xs6_z_e714_reserve lin3xs6_z_f10_guard lin3e227_upper lin3e525_tick.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 lin3e111_marg.BQ valueAt wideMarker.
Local Notation AP := lin3e9_unit.AP.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation frontAt := lin3xs6_z_f27_link.frontAt.
Local Notation frontL := lin3xv4_read.frontL.
Local Notation markFit := lin3xv7_read.markFit.
Section Slot.
Variables (P K:nat) (x:Z) (G:N).
Hypothesis Big : 976<=P.
Hypothesis Lo : (3*tollL P-3*x<=8*4^Z.of_nat P+100*Z.of_nat P)%Z.
Hypothesis Hi : (100*x<=1066*4^Z.of_nat P)%Z.
Hypothesis KP : 1<=K<P.
Hypothesis Dk : (0<=lin3e108_end.UKg K-(lin3e108_end.UKg P-x))%Z.
Hypothesis Gg : (p4 (P-10)<=Z.of_N G-4*(tollL P-x)-12<=64*p4 (Pnx P))%Z.
Local Notation g := (Z.to_N (Z.of_N G-4*(tollL P-x)-12)).
Lemma word_zero mg b r q s : rOK (mg+1) -> lin3ya8_z_xv4_read.wordAt P r b -> 65<=q -> q+2*P+4<=limit P -> margin (mg+1) (p4 (Pnx P)) KV 0 q r s ->
 exists o l e y,lin3f79_base.StepOKL s o l e /\ frontAt (mg+1) (Pnx P) (frontL b) y e /\ q<=y<=q+2*P+3 /\ forall T,den (runsB P b T) 0inf=o (den T 0inf).
Proof.
 intros R1 W Lq Lim M. destruct b as [sv|];cbn [lin3ya8_z_xv4_read.wordAt lin3xv4_read.frontL] in *.
 - destruct W as (-> & Pb & Ch & Rb). pose proof (lin3f27_link.limit_mono P (2*P+1) ltac:(lia)) as L2.
   assert (WE:lin3e723_train.wideEnough P q) by (unfold lin3e723_train.wideEnough;lia).
   destruct (lin3ya4_miss1.older_word 0 P ltac:(lia) ltac:(lia) sv (mg+1) q s Ch Pb Rb R1 Lq WE M) as (o & l & e & S0 & M0 & D).
   exists o,l,e,(q+(2*P+3+0)). split;[exact S0|]. split;[exact M0|]. split;[lia|exact D].
 - subst r. do 2 eexists. exists s,q. split;[exact (lin3f79_base.vtrainC_okL [] s s eq_refl)|]. split;[exact M|]. split;[lia|reflexivity].
Qed.
Theorem lean_slot mg a b q s : rOK mg -> rOK (mg+1) -> lin3ya8_z_xv4_read.slotRead P G a b -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+4*P+13<=limit P -> margin mg (p4 P) KE 0 q 3 s ->
 exists o l e y,lin3f79_base.StepOKL s o l e /\ frontAt (mg+1) (Pnx P) (frontL b) y e /\ q<=y<=q+4*P+10 /\
  forall T,den (trailRuns [sixGap P] (lin3xt2_walk.leanRearG P x G K a b T)) 0inf=o (den T 0inf).
Proof.
 intros R0 R1 W Q Lim H.
 destruct (lin3exi_bottom.size_facts P Big) as (w & EW & Ew & Wp & T1 & T2 & _).
 assert (Hl:(p4 (P/2)<=p4 (P-10))%Z) by (apply lin3x11_debris.p4_mono;pose proof (Nat.div_mod_eq P 2);lia).
 assert (Hp:(p4 (P/2)<=p4 P)%Z) by apply lin3xv7_read.half_le.
 assert (Pu:(p4 P<=p4 (Pnx P))%Z) by (apply lin3x11_debris.p4_mono;unfold Pnx;lia).
 destruct (lin3xt2_read.tail_ok P K x Big Lo Hi KP Dk) as (Fl & Ll & Lr).
 pose proof (lin3f27_link.p4_nonneg (P-10)) as N0.
 assert (Fit:Forall (markFit P) (sixGap P::lin3xt2_read.tailGs P K x)).
 { constructor;[exact (lin3xv9_read.six_fit P P ltac:(lia) ltac:(pose proof (Nat.div_mod_eq P 2);lia) (le_n _))|]. eapply Forall_impl;[|exact Fl]. intros h Hh. cbv beta in Hh. unfold lin3xv7_read.markFit. lia. }
 assert (Rf:markFit P g) by (unfold lin3xv7_read.markFit;lia).
 assert (Rr:rN g=rN G).
 { unfold rN. apply Nat2Z.inj. rewrite !N_nat_Z,!N2Z.inj_mod,Z2N.id by lia. change (Z.of_N 4) with 4%Z.
   replace (Z.of_N G-4*(tollL P-x)-12)%Z with (Z.of_N G+(-(tollL P-x)-3)*4)%Z by ring. apply Z_mod_plus_full. }
 destruct (lin3ya4_miss1.first_train 0 P ltac:(lia) ltac:(lia) K _ _ g mg q s Fit ltac:(intro b0;cbn [lin3exi_bottom.endRes];apply Lr) ltac:(lia) ltac:(cbn [length];rewrite Ll;lia) Rf R0 R1 Q Lim (or_introl H)) as (o & l & e & Run & Mg & D).
 cbn [length] in Mg. rewrite Ll,Rr in Mg. replace (q+(S (P-K+1)+K+3)) with (q+P+5) in Mg by lia.
 assert (Sh:forall T,trailRuns [sixGap P] (lin3xt2_walk.leanRearG P x G K a b T)=trailRuns (sixGap P::lin3xt2_read.tailGs P K x) (runsA K (Some g) (runsA P a (runsB P b T)))) by reflexivity.
 destruct a as [y|];cbn [lin3ya8_z_xv4_read.slotRead] in W.
 - destruct W as (Rg & Yr & Wb). rewrite Rg in Mg.
   destruct (lin3ya4_miss1.next_train 0 P ltac:(lia) ltac:(lia) P y (mg+1) (q+P+5) e ltac:(pose proof (Nat.div_mod_eq P 2);lia) ltac:(unfold lin3xv7_read.markFit;lia) R1 ltac:(lia) ltac:(lia) Mg) as (o2 & l2 & e2 & Run2 & M2 & D2).
   destruct (word_zero mg b (rN y) (q+P+5+P+2) e2 R1 Wb ltac:(lia) ltac:(lia) M2) as (o3 & l3 & e3 & y3 & Run3 & M3 & W3 & D3).
   do 2 eexists. exists e3,y3. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run2 Run3))|]. split;[exact M3|]. split;[lia|].
   intro T. rewrite Sh,D,D2,D3. reflexivity.
 - destruct (word_zero mg b (rN G) (q+P+5) e R1 W ltac:(lia) ltac:(lia) Mg) as (o3 & l3 & e3 & y3 & Run3 & M3 & W3 & D3).
   do 2 eexists. exists e3,y3. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run Run3)|]. split;[exact M3|]. split;[lia|].
   intro T. rewrite Sh,D. cbn [runsA]. rewrite D3. reflexivity.
Qed.
End Slot.
Section Lean.
Variables (d:ldat) (r:Z) (x m i:nat).
Hypothesis H : lin3xv4_link.leanDate d r x m i.
Local Notation P := (dP d).
Local Notation rowGrow := lin3f27_link.rowGrow.
Theorem lean_guards : lin3f26_generic.row_guards d r (S x) (x/2) (m-S x).
Proof.
 pose proof (lin3ya8_z_xv4_link.layers d r x m i H) as Ly. pose proof (lin3ya8_z_xv4_link.band d r x m i H) as (By & _). pose proof (lin3ya8_z_xv4_link.half_le x) as Hx.
 pose proof H as (_ & _ & _ & Rd & Jm & X12 & _). destruct (Rd ltac:(lia)) as (V & L & _). destruct V as (D & _ & Cap & _).
 destruct (lin3e663_drift.reached_bar d r x (x/2) (le_n _) By) as (Fo & Wx).
 pose proof (proj2 (lin3e663_drift.next_bar d r x i D Cap L Fo)) as N1. pose proof (lin3xe5_cut.retreat_two i) as R2.
 assert (H6:6<=x/2) by (apply Nat.div_le_lower_bound;lia).
 intros a Ja. cbv zeta. destruct (Ly a Ja) as (Z0 & Kp & Fi & _). split;[exact Z0|]. split;[|split;[exact Kp|exact Fi]].
 destruct a as [|a];cbn [lin3e716_iter.savedCount].
 - rewrite Nat.add_0_r. lia.
 - destruct (Ly a ltac:(lia)) as (_ & (_ & _ & Fa & _) & _).
   pose proof (proj2 (lin3e663_drift.next_bar d r (S x+a) i D Cap L Fa)) as Dn. rewrite (Nat.add_succ_r (S x) a) in Z0 |- *. lia.
Qed.
Theorem lean_read mg fr q s : rOK mg -> rOK (mg+1) -> 64<=q -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q+(m-S x)*(P+3) -> q+rowGrow d r x m+3<=limit P -> frontAt mg P fr q s ->
 exists o l e y,lin3f79_base.StepOKL s o l e /\ frontAt (mg+1) (Pnx P) (lin3xv4_link.leanFront x) y e /\ q<=y<=q+rowGrow d r x m /\
  forall T,den (lin3xv4_visit.leanRow d r x m T) 0inf=o (den T 0inf).
Proof.
 intros R0 R1 Q64 Lo Hi St.
 pose proof H as (R & Pl & _ & Rd & Jm & X12 & _ & _ & Hb & _ & Last & _ & Cl). destruct (Rd ltac:(lia)) as (V & L & Rp & _ & Li & _).
 pose proof (proj1 (proj1 R)) as Big. pose proof (lin3ya8_z_xv4_link.half_le x) as Hx. pose proof (lin3ya8_z_xv4_link.slot_ok d r x m i H) as Sl.
 destruct (lin3f56_lean.lean_triple d r (S x) Pl Rp ltac:(lia) Cl) as (Hp & Hm & He).
 pose proof lean_guards as Gd. assert (R1':(1<=mg)%Z) by (unfold rOK in R0;lia).
 unfold rowGrow in *. unfold lin3xv4_visit.leanRow,lin3e766_roll.afterPasses.
 assert (Et:exists a,m-S x=S a /\ m-x=S (S a)) by (exists (m-S x-1);lia). destruct Et as (a & Et & Et'). rewrite Et,Et' in *.
 assert (Sa:savedCount d r (S x) (x/2) (S a)=wideMarker d r (m-1)) by (cbn [lin3e716_iter.savedCount];f_equal;lia).
 assert (Sb:savedCount d r x (x/2) (S (S a))=wideMarker d r (m-1)) by (cbn [lin3e716_iter.savedCount];f_equal;lia).
 rewrite Sa. rewrite Sb in *. rewrite (Nat.mul_succ_l (S a)) in Hi|-*. set (pr:=S a*(P+3)) in *.
 pose proof (lin3e725_tag.emitted_tags d r (m-1) Pl) as Tg. replace (S (m-1)) with m in Tg by lia. destruct Tg as [Len Tg].
 set (c:=wideMarker d r (m-1)) in *.
 destruct (lin3xs6_z_f27_link.gaps_front mg P fr _ q s R1' ltac:(lia) Tg Q64 ltac:(rewrite Len;lia) St) as (e1 & E1 & M1). rewrite Len in M1. pose proof (lin3f27_link.gapAdj_le fr c) as Adj.
 pose proof (lin3f79_base.vtrainC_okL _ _ _ E1) as Run1.
 set (f:=match fr with lin3f27_link.F1=>true | _=>false end).
 assert (M1':lin3xs6_z_f17_row.rowAt mg P f (q+c-lin3f27_link.gapAdj fr c) 3 e1).
 { unfold f. destruct c as [|c0];[lia|]. unfold lin3xs6_z_f27_link.frontAt in M1. destruct fr;exact M1. }
 destruct (lin3xs6_z_f80_f26_generic.row_rewind_c d r (S x) ltac:(lia) Li Hp Hm He mg (S x) (x/2) (S a) R1' (le_n _) Gd f (q+c-lin3f27_link.gapAdj fr c) e1 ltac:(lia)
   ltac:(fold pr;rewrite Sa;destruct f;lia) M1') as (o2 & l2 & e2 & w & Run2 & M2 & Sz & D2).
 fold pr in Sz. rewrite Sa in Sz. cbn iota in M2,Sz.
 assert (H6:6<=x/2) by (apply Nat.div_le_lower_bound;lia).
 assert (W:q+pr<=w<=q+c+pr+x/2+1) by (destruct f;lia). clear Sz.
 destruct (lin3ya8_z_xv4_link.drop_nums d r x m i H) as (N3 & N4). cbv zeta in N3,N4.
 unfold lin3xv4_visit.leanSlot. cbv zeta. destruct (lin3e729_caller.returnFields d r x) as [[[j G] sa] sb].
 destruct Sl as (Gg & Rs & Ff).
 destruct (lean_slot P _ (lin3e570_row.rowPrice d r x) G Big (lin3ya8_z_xv4_link.low_band d r x m i H) Hb N3 N4 Gg mg sa sb w e2 R0 R1 Rs ltac:(lia) ltac:(lia) M2) as (o3 & l3 & e & y & Run3 & M3 & Wy & D3).
 do 2 eexists. exists e,y. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run2 Run3))|].
 split;[rewrite <-Ff;exact M3|]. split;[lia|].
 intro T. rewrite lin3e20_zone.trailRuns_den,lin3e331_unit.markers,D2,D3. reflexivity.
Qed.
End Lean.
