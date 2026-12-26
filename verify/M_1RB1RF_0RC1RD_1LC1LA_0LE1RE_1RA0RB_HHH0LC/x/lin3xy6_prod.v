(* lin3xy6_prod, by hand (stage lin3xy6): THE CHILD STEP FROM ROW STATES.
   CleanK   : every row from two up has a state (lin3xy6_rows.GoodK), the row above a Carry row is Paid, the top dates; nothing is asked of row three or of any other index.
   pass_K   : the entry passes the rows (lin3xx7_pass.pass_all).   rows_B : they are lin3xy6_step.RowsB, with the costs of the extra turns, together at most a sixteenth of the exit size.
   HeadAt   : root, stop and row two as one argument (the crossing and the child's head; lin3ya4_three3.HeadPart with a stop gives it).   HeadCarry : the same with row two carrying, row three's deadline raised.
   step_K, step_carryK : HeadAt (HeadCarry) and CleanK -> the machine's step.   No level cap, no width, no test; no level, no step bound. *)
From L3 Require lin3xy6_step lin3xy6_rows lin3xy6_olds lin3xx7_pass lin3xx7_cover lin3xx7_grow lin3xs4_rows lin3xv4_entry lin3xs4_kid lin3v23_low lin3v05_band lin3v22_rows lin3v22_cap lin3f59_rows lin3f63_eight lin3e684_depth lin3xs6_z_x32_frame lin3ya8_z_xs4_kid lin3i22_rear lin3v05_end lin3ya4_gen lin3ya4_car0 lin3ya4_car2 lin3xs6_z_w37_chain.
From BusyCoq Require BB62 Individual62 TM.
From Coq Require Import Arith List ZArith NArith Lia Bool.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require Import lin3e41_tow lin3e41_fin lin3e20_zone lin3e38_lvl lin3xu0_state lin3xv6_kind lin3xv6_link lin3xv6_cover lin3xv4_state lin3ya6_lcover lin3xx7_state.
From L3 Require Import lin3e223_place lin3e671_law lin3e668_law lin3e221_loop lin3e437_six lin3e554_source lin3e653_start lin3e565_tail lin3e725_tag lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3f34_entry lin3f34_rows lin3f35_data lin3f49_tail lin3f50_ten lin3xs6_z_f50_ten lin3e584_row lin3e684_depth lin3f55_class lin3e735_train lin3e735_read lin3e640_edge lin3e640_stop lin3e762_edge lin3f59_rows lin3v22_rows lin3f31_ten lin3xs6_z_f10_guard.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Transparent lin3e668_law.finalCall lin3e223_place.upperP.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation rowsX := lin3xx7_grow.rowsX.
Local Notation tot := lin3xx7_grow.tot.
Local Notation cost := lin3xu0_level.cost.
Local Notation olds := lin3xy6_olds.olds.
Local Notation GoodK := lin3xy6_rows.GoodK.
Local Notation limit := lin3e714_train.limit.
Local Notation low10R := lin3xs6_z_v23_chain.low10R.
Local Notation RowsB := lin3xy6_step.RowsB.
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Notation finalK k := (finalCall (rootDate k)).
Local Opaque lin3e227_upper.tollL lin3e9_unit.AP lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e570_row.rowPrice lin3e671_law.rootDate lin3e729_caller.returnFields.
Section Prod.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Local Notation P := (upperP k).
Hypothesis Kz : k=z+7.
Hypothesis Z2 : 2<=z.
Let Z1 : 1<=z := Nat.le_trans _ _ _ (Nat.le_succ_diag_r 1) Z2.
Lemma k7p : 7<=k. Proof. clear -Kz. lia. Qed.
Variable sts : nat->xstate.
Definition CleanK : Prop := (forall i,i<3+z -> GoodK k i (sts i)) /\ (forall i,xCarry (sts i)=true -> i<3+z -> S i<=z) /\ (forall j,j<3+z -> xCarry (sts j)=true -> sts (S j)=Old (Reg Paid)) /\ topDates k.
Hypothesis Cl : CleanK.
Theorem pass_K : lin3xv4_entry.PassL n0 z (xrowsB k 1 false (rowsX k sts 1 (2+z))).
Proof.
 pose proof Cl as (G & N & A & _). intros R c Start.
 assert (Lk:lin3xx7_pass.linked (rowsX k sts 1 (2+z))=true) by (apply lin3xx7_cover.linkedX;intros i I E;pose proof (N i E ltac:(lia));split;[lia|exact (A i ltac:(lia) E)]).
 exact (lin3xx7_pass.pass_all n z (rowsX k sts 1 (2+z)) R c Kz (lin3xx7_grow.rowsX_len k sts 1 (2+z)) Lk (lin3xx7_cover.factsX k sts (2+z) 1 (fun i I=>proj1 (G i ltac:(lia)))) Start).
Qed.
Definition extras : nat := xcosts k 2 (xCarry (sts 1)) (rowsX k sts 2 (S z)).
Lemma extras_small : extras<=tot k (S z) /\ cost k 2 true<=tot k (S z) /\ 16*tot k (S z)<=dP (profile k (S z)).
Proof.
 pose proof Cl as (G & N & A & _). pose proof k7p as K. split; [|split].
 - unfold extras. pose proof (lin3xx7_grow.costs_tot k sts z N (S z) 2 (xCarry (sts 1)) ltac:(lia) ltac:(intros;exact Z2)) as Q. lia.
 - pose proof (lin3xx7_grow.tot_mono k 3 (S z) ltac:(lia)) as Q. change (tot k 3) with (0+cost k 0 true+cost k 1 true+cost k 2 true) in Q. lia.
 - pose proof (lin3xx7_grow.tot_small k z K (lin3xv6_cover.c24 n0 z Kz) ltac:(lia)) as B.
   destruct (lin3xs4_rows.scale_big n0 z Kz Z1) as (_ & TC).
   assert (S4:dP (profile k (S z))=Pnx (Pnx (Pnx (dP (rD k z))))) by (rewrite (lin3xu0_row.row_size k z K ltac:(lia));reflexivity).
   rewrite S4 in TC|-*. unfold Pnx in *. lia.
Qed.
Theorem rows_B la lb hh cb mg3 fr3 (b:bool) : (22<=mg3<=23)%Z -> 2*dP (profile k (S z))+64<=low10R la lb n hh cb -> lin3xy6_rows.Raised k 1 b fr3 (sts 1) ->
 exists mgo gB,RowsB la lb (cost k 1 b) extras n z hh cb mg3 fr3 mgo gB (xrowsB k 1 b (rowsX k sts 1 (2+z))).
Proof.
 intros B LF Rs. pose proof Cl as (G & N & A & Td). pose proof k7p as K. destruct extras_small as (Xt & _ & Xs).
 pose proof (lin3xy6_olds.old_limit n z Kz) as RL. cbv zeta in RL.
 assert (E0:k-7-z=0) by lia. unfold lin3xy6_step.RowsB. cbv zeta. rewrite E0,Nat.add_0_r.
 set (lo:=low10R la lb n hh cb) in *. set (D:=dP (profile k (S z))) in *.
 set (hi3:=limit (upperP k)+upperP k+2+finalCall (lin3e671_law.rootDate k)/2+S (finalCall (lin3e671_law.rootDate k)-horizonX k)*(Pnx (upperP k)+3)+horizonX k/2+3*Pnx (upperP k)+10) in *.
 assert (DT:128<=D) by (destruct (origin_basic k z K ltac:(lia)) as (_ & _ & L & _);exact L).
 assert (ZD:8*z+8<=D).
 { destruct (lin3v05_band.top_facts k z Kz) as (_ & HTz & _ & _ & Hzz & _). cbv zeta in HTz. fold D in HTz. clear -HTz Hzz. lia. }
 assert (P3D:Pnx (PL k 3)<=D).
 { unfold D. rewrite lin3e684_depth.price_at. change (Pnx (PL k 3)) with (PL k 4). replace (4+S z) with (S z+4) by lia. rewrite <-lin3f63_eight.lift_PL. apply le_liftP. }
 pose proof (lin3f27_link.limit_mono (PL k 3) D ltac:(unfold Pnx in P3D;lia)) as LM3.
 set (sl:=cost k 1 b) in *.
 assert (SH:sl<=hi3).
 { unfold sl. apply (Nat.le_trans _ (cost k 1 true)); [destruct b;[apply le_n|apply Nat.le_0_l]|]. unfold cost,lin3xu0_level.cost. change (dP (rD k 1)) with (Pnx (Pnx (upperP k))). unfold hi3. assert (E4:Pnx (Pnx (upperP k))=4*Pnx (upperP k)+8) by (unfold Pnx;lia). rewrite E4.
   assert (Hm:rM k 1<=horizonX k/2) by (change (rM k 1) with (lin3e565_tail.thirdLength (horizonX k));unfold lin3e565_tail.thirdLength;apply Nat.div_le_lower_bound;[lia|];pose proof (Nat.Div0.mul_div_le (horizonX k-9) 4);lia).
   pose proof (Nat.mul_le_mono_r 1 (S (finalCall (lin3e671_law.rootDate k)-horizonX k)) (Pnx (upperP k)+3) ltac:(lia)) as MM. revert MM. generalize (S (finalCall (lin3e671_law.rootDate k)-horizonX k)*(Pnx (upperP k)+3)). intros AA MM. clear -Hm MM. lia. }
 assert (E3:dP (rD k 1)=PL k 3) by reflexivity.
 assert (Gw:lin3xy6_rows.grew k sts 1 b (2+z)=olds k z+sl+extras).
 { unfold lin3xy6_rows.grew,lin3xy6_olds.olds,extras,sl. change (2+z) with (S (S z)) at 2. rewrite lin3xx7_grow.rowsX_S. cbn [xcosts]. lia. }
 assert (Lf:liftP (2+z) (dP (rD k 1))=D).
 { rewrite E3,lin3f63_eight.lift_PL. replace (2+z+3) with (4+S z) by lia. rewrite <-lin3e684_depth.price_at. reflexivity. }
 assert (RL2:hi3+olds k z+3*D+Pnx D+40<=limit (PL k 3)) by exact RL.
 destruct (lin3xy6_rows.rows_link k sts K (2+z) 1 b fr3 mg3 lo (hi3-sl) ltac:(lia) (fun i I=>G i ltac:(lia)) (fun i I1 I2 E=>A i ltac:(lia) E) (fun _=>Rs) ltac:(lia) ltac:(clear -LF;lia)
   ltac:(rewrite Lf;clear -LF ZD B;lia) ltac:(rewrite Gw,E3;clear -RL2 Xt Xs SH;lia)) as (mgo & Mo & L1).
 replace (2+z) with (3+z-1) in L1 at 2 by lia. rewrite (lin3xy6_rows.last_front k sts z 1 fr3 Kz Z1 (fun i I=>G i (proj2 I)) Td),Lf,Gw in L1.
 exists mgo,(olds k z+sl+extras).
 split;[exact SH|]. split;[unfold rOK;lia|]. split;[exact L1|]. split;[apply le_n|].
 destruct (origin_basic k z K ltac:(lia)) as (A0 & M & L & _). destruct (both_regular k (S z) ltac:(lia)) as [RA _].
 intros w Ex. assert (Ex2:=Ex). unfold tenFull in Ex2. cbv zeta in Ex2. rewrite Nat.add_0_r in Ex2. change (lastPhase 0) with 3 in Ex2. destruct Ex2 as (s & p & v0 & St & Band & Ten & Exa & LP).
 split.
 - pose proof (ten_form _ _ v0 w Ten Exa) as F.
   assert (Tg:pricesFit (profile k (S z)) (originR k z) 10 5).
   { refine (original_prices _ _ 10 A0 (Nat.lt_0_succ 9) (marker_room _ RA M) _).
     pose proof (LP : lastPrices (profile k (S z)) (originR k z) 3) as LP3. destruct LP3 as [_ V]. exact (V 9 ltac:(lia)). }
   destruct Tg as [Len _]. rewrite F. do 4 eexists. split;[reflexivity|]. rewrite last_length,Len. reflexivity.
 - refine (ten_guard0 _ _ _ F1 _ _ _ s p v0 w RA A0 M L (ten_word _ _ RA A0 M L LP) _ _ _ eq_refl _ _ _ _ St Band Ten Exa LP).
   + unfold rOK. lia.
   + unfold rOK. lia.
   + clear -LF. lia.
   + fold D. cbn [gapAdj]. clear -LF ZD Mo B. lia.
   + fold D. clear -RL2 LM3 SH Xt Xs P3D. assert (Q:limit (PL k 3)+D<=limit D) by (unfold lin3e714_train.limit;rewrite !Nat.pow_2_r;unfold Pnx in P3D;clear -P3D;nia). lia.
   + fold D. pose proof (lin3f27_link.limit_mono D (Pnx D) ltac:(unfold Pnx;lia)) as LM. clear -RL2 LM3 LM SH Xt Xs P3D. assert (Q:limit (PL k 3)+D<=limit D) by (unfold lin3e714_train.limit;rewrite !Nat.pow_2_r;unfold Pnx in P3D;clear -P3D;nia). lia.
   + unfold lin3xy6_step.yhiO. cbv zeta. rewrite E0,Nat.add_0_r. fold D hi3. clear -SH. lia.
Qed.
Definition Step : Prop := forall src:Q*tape,c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk n z) src -> lin3ya8_z_xs4_kid.lineStep n z src.
Hypothesis K4 : k mod 4=0.
Lemma step_any la lb hh cb TD rc mg fr b : (22<=mg<=23)%Z -> lin3xs4_kid.sizes n hh cb -> rc<=6*P+18 -> lin3xy6_rows.Raised k 1 b fr (sts 1) ->
 lin3xy6_step.CrossB n TD (xrowsB k 1 false (rowsX k sts 1 (2+z))) (xrowsB k 1 b (rowsX k sts 1 (2+z))) -> lin3ya4_car0.HeadS la lb (cost k 1 b) n TD hh rc cb mg fr -> Step.
Proof.
 intros Mg Sz Rc Rs Cr Head src Start Nx. destruct extras_small as (X1 & X2 & X3).
 destruct (rows_B la lb hh cb mg fr b Mg (lin3v23_low.low_floorR la lb n z hh cb Kz (proj2 (proj2 Sz))) Rs) as (mgo & gB & Rw).
 destruct (lin3xy6_step.step_B la lb _ _ n0 z TD hh rc cb mg fr mgo gB _ _ src Kz K4 Z1 (proj2 (proj1 Sz)) Rc (proj2 Sz) Cr (tot k (S z)) X1 X2 X3 Head Rw pass_K Start Nx) as (d & R & Ou & Hd).
 exists d. split;[exact R|]. unfold lin3xs6_z_x32_frame.lineEntry. do 5 eexists. split;[exact Ou|exact Hd].
Qed.
Definition HeadAt : Prop := exists la lb hh cb TD rc mg fr,(22<=mg<=23)%Z /\ lin3xs4_kid.sizes n hh cb /\ rc<=6*P+18 /\ lin3ya4_gen.SiteG n TD /\ lin3xs6_z_w37_chain.childHeadX la lb n TD hh rc cb mg fr.
Definition HeadCarry : Prop := exists hh cb TD mg,(22<=mg<=23)%Z /\ lin3xs4_kid.sizes n hh cb /\
 lin3xy6_step.CrossB n TD (xrowsB k 1 false (rowsX k sts 1 (2+z))) (xrowsB k 1 true (rowsX k sts 1 (2+z))) /\ lin3ya4_car0.HeadS lin3ya4_prop.none lin3ya4_prop.none (lin3ya4_car2.slack k) n TD hh (6*P+18) cb mg FE.
Theorem step_K : HeadAt -> Step.
Proof.
 intros (la & lb & hh & cb & TD & rc & mg & fr & Mg & Sz & Rc & Site & Head).
 refine (step_any la lb hh cb TD rc mg fr false Mg Sz Rc ltac:(discriminate) (fun U c Bt=>Site _ c Bt) _).
 intros U h a t g R Fb Td Pay. destruct (Head U h a t g R Fb Td Pay) as (e & y & o & l & R1 & R2 & R3 & (W1 & W2) & W3 & D). exists e,y,o,l.
 split;[exact R1|]. split;[exact R2|]. split;[exact R3|]. change (cost k 1 false) with 0. rewrite Nat.sub_0_r,Nat.add_0_r. exact (conj (conj W1 W2) (conj W3 D)).
Qed.
Theorem step_carryK : xCarry (sts 0)=true -> HeadCarry -> Step.
Proof.
 intros Cy (hh & cb & TD & mg & Mg & Sz & Cr & Head). pose proof Cl as (G & _ & A & _). pose proof k7p as K.
 refine (step_any _ _ hh cb TD _ mg FE true Mg Sz (le_n _) _ Cr Head).
 intros _. split;[exact (A 0 ltac:(lia) Cy)|]. split;[reflexivity|]. apply (carry_raises k 0 K ltac:(lia)).
 pose proof (lin3xx7_cover.factX k 0 _ (proj1 (G 0 ltac:(lia)))) as F. rewrite (carry_is _ Cy) in F. exact F.
Qed.
End Prod.
