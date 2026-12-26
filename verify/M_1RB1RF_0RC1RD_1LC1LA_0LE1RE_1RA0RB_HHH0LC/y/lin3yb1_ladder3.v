(* lin3yb1_ladder3 (stage lin3yb1): THE LADDER AT THE LINE'S ROOT C = 4m+15, price x at most AP with 352 X < 15 A.  X = 4^P, A = 12P+16+4x.
   slot_exact : the slot at C is (Some (train_cost P b c), Some gf), b = lx k (4m+13), c = lx k (4m+14) (lin3yb1_mslot.slot_three with the prices named);
   read_word  : the pass reads cascadeBack P j over it when the fee's rest holds the word of size 2P+2 (twin of lin3xv7_three.rung_read_three on lin3xy3_read);
   read_zero7, read_take7 : rung 0, the rest with a small room, or a rung of the KE ladder takes it (twins of lin3xw8b_root.room0_read7, rung0_read7);
   high_three : lin3yb1_mroot.lawful.   The visit is lin3xy3_ladder.visit_low.   No level, no step bound, not a statement that the machine never halts. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3d25_window lin3e108_end lin3e20_zone lin3e221_loop lin3e223_place lin3e227_upper lin3e257_measured lin3e259_index lin3e323_base lin3e323_land lin3e34_tr lin3e38_sz lin3e41_tow lin3e512_turn lin3e525_tick lin3e530_ledger lin3e544_head lin3e573_order lin3e594_pass lin3e594_prefix lin3e664_solid lin3e665_align lin3e669_align lin3e672_lean lin3e717_cap lin3e9_unit lin3f27_fold lin3h05_origin lin3h15_base lin3h15_e504_class lin3h15_e504_hist lin3h15_e505_step lin3h17_e512_turn lin3h17_e546_gate lin3h68_root lin3h70_root lin3h90_root lin3h92_meter lin3r_rules lin3s6_kd lin3w09_root lin3x03_quiet lin3x03_root lin3x03_site lin3x05_slot lin3x08_ready lin3x08_tick lin3x10_contact lin3x10_root lin3x10_mergeroot lin3x17_rootq lin3exi_walk lin3xe3_num lin3xe3_root lin3e695_drop lin3e695_band lin3e695_base lin3e695_edge lin3e716_rear lin3e271_full lin3e288_reserve lin3e257_gate lin3e672_budget.
From L3 Require lin3r13_tlaw lin3yb1_mnum lin3yb1_mslot lin3ya7_exit lin3x03_mid lin3xu2_core lin3xu2_row lin3xu2_inst lin3xu3_back lin3e776_enough lin3e774_residue lin3e772_index lin3xt2_walk lin3e659_bound lin3e664_prefix lin3e669_origin lin3e15_cross lin3e15_ucls lin3e38_fin lin3e38_win lin3e38_lvl lin3s7_blk lin3e679_cfz lin3e570_row lin3e551_read lin3xu3_num.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3d25_window.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e9_unit lin3e221_loop lin3e223_place lin3h05_origin lin3e512_turn lin3h15_e504_hist lin3e41_tow lin3e20_zone lin3e34_tr.
Import ListNotations.
From L3 Require Import lin3e525_tick lin3h15_base lin3h15_e505_step lin3h17_e512_turn lin3h17_e546_gate.
From L3 Require Import lin3b1_jump lin3e35_hcr lin3e35_kap lin3e15_ucls lin3e11_inv lin3e8_arith lin3e9_inv.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation passGaps := lin3e594_prefix.passGaps.
Local Notation saved := lin3e594_prefix.saved.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation scale := lin3e774_residue.scale.
Local Notation intact := lin3e664_solid.intact.
Local Notation low n := (lin3e257_measured.lowD (level n) 3).
Local Notation seed n := (@lin3h15_e504_hist.due true (level n) 0).

From L3 Require lin3yb1_mway lin3yb1_mread lin3xy3_scan lin3xy3_read lin3ya7_step lin3ya7_roots lin3xv7_num lin3xv7_read lin3xu3_num lin3xu2_seed lin3xu2_enter lin3e775_seed lin3xs6_z_e727_six lin3xs6_z_h97_link lin3xs6_z_v13_scan lin3xs6_z_i42_link lin3ya8_z_xu3_core lin3xs6_z_f10_guard lin3xs6_z_x11_rowm lin3e716_iter lin3f27_link lin3i03_meter lin3e714_train lin3xd0_row lin3h78_wide lin3w09_rect lin3e39_sz lin3v13_scan.
Local Open Scope nat_scope.
Local Notation lx := lin3yb1_mnum.lx.
Local Notation oddSlot := lin3yb1_mslot.oddSlot.
Local Notation backB := lin3yb1_mway.backB.
Local Notation P n := (upperP (level n)).
Local Notation X n := (4^Z.of_nat (upperP (level n)))%Z.
Local Notation firstOverL := lin3h68_root.firstOverL.
From L3 Require lin3xu2_seed lin3xy3_ladder lin3yb1_rest3 lin3yb1_mlaw lin3yb1_mroot lin3xw8b_num lin3xw8b_read lin3xw8_pick lin3xv7_three lin3xv7_root lin3xu2_fall lin3e722_place lin3e724_tok lin3e722_price lin3e42_fast lin3f23_bottom lin3xu3_core lin3xx1_rest lin3e93_sweep lin3xt9_core lin3h99_price lin3xs6_z_x17_rootq lin3x17_rootq lin3h15_e505_pay lin3e257_gate lin3yb1_own.
Import lin3xu2_core lin3xu2_row lin3e775_walk.
Local Open Scope nat_scope.
Local Notation charge := lin3e772_index.chargeAt.
Local Notation AP := lin3e9_unit.AP.
Local Notation train := lin3e271_full.train_cost.
Local Notation early := lin3e722_price.earlyPrice.
Local Notation FV := lin3f27_link.FV.
Local Notation readAt := lin3yb1_mread.readAt.
Local Opaque lin3xw8b_num.thinF.
Lemma outR_lx ka v j : 7<=ka -> j=markerAt 2 v -> lin3e257_gate.outR (lin3e257_measured.lowD ka 3) (@due true ka v) j=lx ka v.
Proof. intros K ->. unfold lin3yb1_mnum.lx. rewrite (lin3h70_root.bottom_priceL true ka v _ ltac:(lia)). symmetry. exact (@lin3h15_e505_pay.mark_out true ka v _ ltac:(lia)). Qed.
Theorem slot_exact n m : 7<=level n -> (forall Q,Q<=4*m+14 -> @rootLimit true (level n) Q) -> exists gf,
 lin3x03_mid.cutRow n m 3=(markerAt 2 (4*m+15),sixGap (P n),Some (train (P n) (lx (level n) (4*m+13)) (lx (level n) (4*m+14))),Some gf) /\
 early (P n) (lx (level n) (4*m+13)) /\ early (P n) (lx (level n) (4*m+14)) /\ lin3h97_link.pairOK (P n) (train (P n) (lx (level n) (4*m+13)) (lx (level n) (4*m+14))) gf.
Proof.
 intros K H.
 assert (E:lin3x03_mid.cutRow n m 3=@advance true (level n) (S (S (2*((2*m+4)+2)))) (@advance true (level n) (S (2*((2*m+4)+2))) (@advance true (level n) (2*((2*m+4)+2))
   (startRow ((2*m+4)+2) (@lin3h17_e512_turn.refund true (level n) (2*m+4)))))) by reflexivity.
 rewrite lin3x17_rootq.three_adv in E.
 pose proof (proj1 (lin3xs6_z_x17_rootq.root_slot n m K H)) as Sl. rewrite E in Sl|-*. clear E. change (dP (low n)) with (P n) in Sl. cbn [lin3i42_link.botOKG] in Sl. destruct Sl as (_ & _ & Pr).
 destruct (lin3h99_price.tops (2*m+4)) as (_ & _ & _ & _ & T5). destruct (lin3h99_price.tops ((2*m+4)+2)) as (_ & T6 & _).
 pose proof (lin3yb1_mslot.early n K (S (2*((2*m+4)+2))) (S ((2*m+4)+2)) _ H ltac:(lia) ltac:(lia) ltac:(rewrite T5;f_equal;lia)) as Pb.
 pose proof (lin3yb1_mslot.early n K (S (S (2*((2*m+4)+2)))) (S ((2*m+4)+2)) _ H ltac:(lia) ltac:(lia) ltac:(rewrite T6;f_equal;lia)) as Pc.
 assert (V1:lin3e257_gate.outR (low n) (@due true (level n) (S (2*((2*m+4)+2)))) (S ((2*m+4)+2))=lx (level n) (4*m+13)).
 { replace (S (2*((2*m+4)+2))) with (4*m+13) by lia. apply outR_lx;[exact K|]. unfold lin3e259_index.markerAt. apply (Nat.div_unique _ 2 _ 0);lia. }
 assert (V2:lin3e257_gate.outR (low n) (@due true (level n) (S (S (2*((2*m+4)+2))))) (S ((2*m+4)+2))=lx (level n) (4*m+14)).
 { replace (S (S (2*((2*m+4)+2)))) with (4*m+14) by lia. apply outR_lx;[exact K|]. unfold lin3e259_index.markerAt. apply (Nat.div_unique _ 2 _ 1);lia. }
 eexists. split;[|split;[rewrite <-V1;exact Pb|split;[rewrite <-V2;exact Pc|rewrite <-V1,<-V2;exact Pr]]].
 rewrite <-V1,<-V2. f_equal. f_equal. f_equal. unfold lin3e259_index.markerAt. rewrite Nat.sub_diag,Nat.add_0_l. apply (Nat.div_unique _ 2 _ 0);lia.
Qed.
Section Rung.
Variables (n C j:nat) (b c:Z) (gf:N).
Local Notation k := (level n).
Local Notation p := (upperP (level n)).
Local Notation x := (lx (level n) C).
Local Notation g := (train (upperP (level n)) b c).
Hypothesis K : 7<=k.
Hypothesis F : firstOverL true k C.
Hypothesis Odd : C mod 2=1.
Hypothesis Cap : (x<=AP p)%Z.
Hypothesis J : k+5+j<p.
Hypothesis J2 : j<=p/2.
Hypothesis On : onStrip p j x.
Hypothesis Eb : early p b.
Hypothesis Ec : early p c.
Hypothesis Pok : lin3h97_link.pairOK p g gf.
Local Notation Br := (backB (fun q=>cascadeBack q j) p x (Some g) (Some gf)).
Lemma c_one : 1<=C. Proof. pose proof (Nat.div_mod_eq C 2). lia. Qed.
Lemma reg_a : lin3e42_fast.RegA p. Proof. exact (lin3e42_fast.regA_PL k 1 ltac:(lia)). Qed.
Lemma fee_top : (Z.of_N g<=64*lin3e93_sweep.p4 (Pnx p))%Z.
Proof.
 destruct (lin3yb1_mnum.lx_nums k C K F c_one) as (Rg & Ch & M4 & _).
 pose proof (lin3e722_place.good_fee p b c reg_a M4 Eb Ec) as (Fu & _). change (Z.to_N _) with g in Fu. pose proof (lin3f27_link.p4_nonneg (Pnx p)). lia.
Qed.
Lemma windowed_x : lin3xu2_seed.windowed p (k+5) x.
Proof. exact (lin3xu2_enter.windowed_root k x ltac:(lia) (lin3yb1_mnum.lx_res k C K F c_one)). Qed.
(* the older word, after the fee's word was read with residue 1 *)
Lemma older y e1 : Pnx p+36<=y -> y+4*p+13<=lin3e714_train.limit p -> lin3xs6_z_e714_reserve.margin (9+1) (lin3e93_sweep.p4 (Pnx p)) lin3e93_sweep.K1 (1-1) (y+2*p+6+1) 1 e1 ->
 exists o l e,lin3i03_meter.StepM e1 o l e /\ lin3xs6_z_i42_link.stateG 10 (Pnx p) (FV,3) (y+(4*p+13)) e /\ forall X,den (runsB p (Some gf) X) 0inf=o (den X 0inf).
Proof.
 intros Y Lim M1. destruct (lin3yb1_mnum.lx_nums k C K F c_one) as (Rg & Ch & M4 & _). pose proof (proj1 Rg) as Big. destruct Pok as (_ & Pb & _ & Rb).
 pose proof (lin3f27_link.limit_mono p (Pnx p) ltac:(unfold Pnx;lia)) as Lm.
 destruct (lin3ya8_z_xu3_core.lone_word (9+1) p 0 (y+2*p+6+1) e1 gf ltac:(lia) ltac:(lia) ltac:(lia) M4 Ch ltac:(lia) ltac:(lia) Pb Rb M1) as (e & It & End).
 do 2 eexists. exists e. split;[exact (lin3xu3_core.itemX 1 _ _ _ It)|]. split.
 - replace (y+(4*p+13)) with (y+2*p+6+1+0+(2*p+3)+3) by lia. exact End.
 - intro X. rewrite <-lin3f23_bottom.frozen_rear. reflexivity.
Qed.
Theorem read_word : (150*charge p (lowered p j x)<=3999*scale p)%Z -> readAt p Br FV (4*p+13).
Proof.
 intros W y s Y Lim Fr. destruct (lin3yb1_mnum.lx_nums k C K F c_one) as (Rg & Ch & M4 & X3 & X0).
 pose proof (lin3xy3_ladder.slot_low n C K F Odd Cap) as Sl.
 pose proof (lin3xy3_read.room_zero p (k+5) j x Rg Ch M4 X3 ltac:(lia) J J2 windowed_x X0 Cap Sl On b c reg_a Eb Ec W) as Rm.
 destruct (lin3xy3_read.low_read p (k+5) j x Rg Ch M4 X3 ltac:(lia) J J2 windowed_x X0 Cap Sl On 1 9 g 1 y s ltac:(lia) ltac:(lia) fee_top Rm ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) Y ltac:(lia) Fr) as (o1 & l1 & e1 & R1 & M1 & D1).
 destruct (older y e1 Y Lim M1) as (o2 & l2 & e2 & R2 & M2 & D2).
 do 3 eexists. split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ R1 R2)|]. split;[exact M2|]. intro X. unfold lin3yb1_mway.backB. rewrite D1,D2. reflexivity.
Qed.
End Rung.
(* rung 0, the fee's rest taken by a small room or by a rung of the KE ladder *)
Definition restOf (p:nat) (x:Z) (g:N) : N := let '(_,(q,n,T,_)):=cascade p 0 x in Z.to_N (Z.of_N g-4-shortCost q n T).
Section Zero.
Variables (n C:nat) (b c:Z) (gf:N).
Local Notation k := (level n).
Local Notation p := (upperP (level n)).
Local Notation x := (lx (level n) C).
Local Notation g := (train (upperP (level n)) b c).
Hypothesis K : 7<=k.
Hypothesis F : firstOverL true k C.
Hypothesis Odd : C mod 2=1.
Hypothesis Cap : (x<=AP p)%Z.
Hypothesis J : k+5+0<p.
Hypothesis On : onStrip p 0 x.
Hypothesis Eb : early p b.
Hypothesis Ec : early p c.
Hypothesis Pok : lin3h97_link.pairOK p g gf.
Local Notation Br := (backB (fun q=>cascadeBack q 0) p x (Some g) (Some gf)).
Lemma facts0 : let '(ws,(q,n,T,v)):=cascade p 0 x in
 length ws=0 /\ 1<=n<=p /\ q=p-0+(p-n) /\ Forall (lin3xv7_read.markFit p) (List.map (fun m=>Z.to_N (m-2)) (List.app ws [v])) /\
 lin3xv7_read.markFit p (Z.to_N (shortToken q n T-2)) /\ lin3e105_skel.rN (Z.to_N (shortToken q n T-2))=0 /\
 (0<=shortCost (p+(p-n)) n T<=274*(scale p*scale p))%Z /\ (shortCost (p+(p-n)) n T mod 4=0)%Z /\
 (n,T)=fst (lin3e775_law.priceSeek p (lowered p 0 x)) /\ lin3xu3_num.stopAt p n T.
Proof.
 destruct (lin3yb1_mnum.lx_nums k C K F (c_one n C 0 K Odd J ltac:(lia))) as (Rg & Ch & M4 & X3 & X0).
 exact (lin3xy3_read.low_facts p (k+5) 0 x Rg Ch M4 X3 ltac:(lia) J ltac:(lia) (windowed_x n C 0 K F Odd J ltac:(lia)) X0 Cap (lin3xy3_ladder.slot_low n C K F Odd Cap) On).
Qed.
Theorem rest_res : (lin3xw8_pick.needR p=8*Z.of_N (LpN (2*p+2))-6*Z.of_nat p-4)%Z -> ((0<Z.of_N (restOf p x g))%Z -> ((Z.of_N (restOf p x g)-lin3xw8_pick.needR p) mod 4=1)%Z) /\ (Z.of_N (restOf p x g)<=64*lin3e93_sweep.p4 (Pnx p))%Z.
Proof.
 intro Ne. destruct (lin3yb1_mnum.lx_nums k C K F (c_one n C 0 K Odd J ltac:(lia))) as (Rg & Ch & M4 & _).
 pose proof (lin3e724_tok.gold p _ _ (reg_a n C 0 K Odd J ltac:(lia)) M4 Eb Ec) as (_ & F1). change (lin3e271_full.train_cost p _ _) with g in F1. pose proof (fee_top n C 0 b c K F Odd J ltac:(lia) Eb Ec) as Gu.
 assert (Md:exists zz,Z.of_nat p=(4*zz)%Z). { apply Nat.Lcm0.mod_divide in M4. destruct M4 as [zz Ez]. exists (Z.of_nat zz). lia. }
 pose proof facts0 as Fa. unfold restOf. destruct (cascade p 0 x) as [ws [[[q n1] T] v]]. destruct Fa as (_ & _ & Q & _ & _ & _ & Cb & C4 & _).
 replace q with (p+(p-n1)) by lia. set (cost:=shortCost (p+(p-n1)) n1 T) in *.
 split.
 - intro Pos. rewrite Z2N.id in * by lia. destruct Md as (zz & Md). clear - F1 C4 Ne Md. lia.
 - destruct (Z_le_gt_dec 0 (Z.of_N g-4-cost)) as [H|H];[rewrite Z2N.id by exact H;lia|pose proof (lin3f27_link.p4_nonneg (Pnx p));lia].
Qed.
Theorem read_zero7 : lin3xw8b_num.room7 p (restOf p x g) 1 -> readAt p Br FV (4*p+13).
Proof.
 intros Rm y s Y Lim Fr. destruct (lin3yb1_mnum.lx_nums k C K F (c_one n C 0 K Odd J ltac:(lia))) as (Rg & Ch & M4 & X3 & X0). pose proof (proj1 Rg) as Big.
 pose proof facts0 as Fa. unfold restOf in Rm. destruct (cascade p 0 x) as [ws [[[q n1] T] v]] eqn:Ec0. destruct Fa as (Len & N & Q & All & Tk & T0 & _).
 assert (Lm:length (List.map (fun m=>Z.to_N (m-2)) (List.app ws [v]))=1) by (rewrite length_map,length_app;cbn [length];lia).
 destruct (List.map (fun m=>Z.to_N (m-2)) (List.app ws [v])) as [|m0 ms] eqn:Em;[discriminate|].
 destruct (lin3xw8b_read.read_drop7 1 9 p m0 ms (2*p+2) _ _ 1 y s ltac:(lia) ltac:(lia) ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) All Tk T0 eq_refl ltac:(rewrite Lm;lia) Rm Y Lim Fr) as (o1 & l1 & e1 & R1 & M1 & D1).
 destruct (older n C 0 b c gf K F Odd J ltac:(lia) Pok y e1 Y Lim M1) as (o2 & l2 & e2 & R2 & M2 & D2).
 do 3 eexists. split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ R1 R2)|]. split;[exact M2|]. intro X.
 unfold lin3yb1_mway.backB,cascadeBack. rewrite Ec0. unfold dropped,shortTape. rewrite Em. replace (q+n1+3) with (S (2*p+2)) by lia. rewrite D1,D2. reflexivity.
Qed.
Theorem read_take7 : lin3xw8b_num.rung_takes p (restOf p x g) -> readAt p Br FV (4*p+13).
Proof.
 intros (w & Wh & CB & Eb7) y s Y Lim Fr. rewrite <-(N2Z.inj_mul 6) in Wh. destruct (lin3yb1_mnum.lx_nums k C K F (c_one n C 0 K Odd J ltac:(lia))) as (Rg & Ch & M4 & X3 & X0). pose proof (proj1 Rg) as Big. destruct Pok as (_ & Pb & _ & Rb).
 pose proof facts0 as Fa. unfold restOf in CB,Eb7. destruct (cascade p 0 x) as [ws [[[q n1] T] v]] eqn:Ec0. destruct Fa as (Len & N & Q & All & Tk & T0 & _).
 destruct ws as [|w0 ws];[|discriminate Len]. cbn [List.app List.map] in All. inversion_clear All as [|? ? Hm _].
 set (g1:=Z.to_N (Z.of_N g-4-shortCost q n1 T)) in *.
 destruct (lin3xw8b_read.read_coll7 1 9 p (Z.to_N (v-2)) (Z.to_N (shortToken q n1 T-2)) g1 gf w y s ltac:(lia) ltac:(lia) M4 Ch
   ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) Hm Tk T0 Wh CB Eb7 Pb Rb ltac:(lia) Lim Fr) as (o & l & e & S1 & Me & D).
 exists o,l,e. split;[exact S1|]. split.
 - unfold lin3xs6_z_i42_link.stateG. cbn [fst snd lin3f27_link.fK lin3h97_link.sH]. replace (y+(4*p+13)) with (y+4*p+13) by lia. exact Me.
 - intro X. unfold lin3yb1_mway.backB,cascadeBack. rewrite Ec0. unfold dropped,shortTape. cbn [List.app List.map].
   replace (q+n1+3) with (2*p+3) by lia. exact (D X).
Qed.
End Zero.
Lemma rest_is P b c x : 1<=P -> (lin3e775_seed.lowStart P x<0)%Z -> restOf P x (train P b c)=Z.to_N (Z.of_N (train P b c)-4-shortCost P P (lin3e775_seed.lowStart P x)).
Proof.
 intros P1 Ls. unfold restOf,lin3xu2_core.cascade,lin3e775_law.priceSeek. rewrite (lin3xx1_rest.seek_any P _ _ P1 Ls). cbn [lin3xu2_fall.later]. rewrite Nat.sub_diag,Nat.add_0_r. reflexivity.
Qed.
(* THE LAW ABOVE 352 X *)
Theorem high_three n z : level n=z+7 -> 9<=level n -> level n mod 4=1 -> lin3yb1_own.rootT (level n)=3 -> (lx (level n) (lin3yb1_own.rootC (level n))<=AP (P n))%Z ->
 (352*X n<15*charge (P n) (lx (level n) (lin3yb1_own.rootC (level n))))%Z -> lin3yb1_mroot.lawful n.
Proof.
 intros Kz K9 K41 T3 Cap Lo. assert (K:7<=level n) by lia. pose proof (lin3yb1_own.own_eq n z Kz K9) as Ec. pose proof (lin3yb1_own.own_over (level n) K) as F.
 pose proof (lin3yb1_mroot.room_a n z Kz K9) as Ra. pose proof (lin3yb1_own.own_band n z Kz K9) as (B1 & _ & _ & _ & _ & B6).
 pose proof (lin3yb1_mroot.mark_half n z Kz K9) as Mh. pose proof (lin3yb1_mroot.law_from n z Kz K9 K41) as Law.
 set (C:=lin3yb1_own.rootC (level n)) in *. set (m:=lin3yb1_own.rootM (level n)) in *. rewrite T3 in Ec,Law. assert (EC:C=4*m+15) by lia. assert (Odd:C mod 2=1) by (rewrite EC;symmetry;apply (Nat.mod_unique _ 2 (2*m+7));lia).
 assert (C1:1<=C) by lia. assert (Hc:C/2=2*m+7) by (rewrite EC;symmetry;apply (Nat.div_unique _ 2 _ 1);lia).
 assert (Dm:(20*Z.of_nat (level n)+999<=Z.of_nat (2*m+6))%Z) by (revert B1 B6 EC Kz K9;generalize (4^(5+z)) C (level n);clear;intros;lia).
 pose proof (lin3e42_fast.regA_PL (level n) 1 ltac:(lia)) as Ra0. change (lin3e38_lvl.PL (level n) 1) with (P n) in Ra0.
 destruct (slot_exact n m K (fun Q H=>proj1 F Q ltac:(lia))) as (gf & Er & Eb & Eg & Pok). rewrite <-EC in Er.
 destruct (lin3xy3_ladder.rung_of (level n) C K F C1 Cap Lo) as (j & J1 & On). destruct (lin3xy3_ladder.rung_room (level n) j K J1) as (J & J2).
 destruct (lin3yb1_mnum.lx_nums (level n) C K F C1) as (Rg & Ch & M4 & X3 & X0). pose proof (proj1 Rg) as Big.
 assert (Pr:forall i,i<S C/2 -> (lin3e573_order.valueAt (low n) (seed n) C i<=AP (P n))%Z).
 { intros i I. destruct (lin3h70_root.bottom_readyL true (level n) K) as [V _]. pose proof V as (D & _ & Cp & _). pose proof (lin3yb1_mnum.mark_le C C1) as ML. destruct (lin3yb1_mway.half_mark n C K Odd) as (_ & _ & _ & _ & _ & Hm).
   exact (Z.le_trans _ _ _ (lin3e573_order.mark_order (low n) (seed n) C i C (markerAt 2 C) D Cp ltac:(lia) ltac:(lia) (le_n _) ltac:(lia)) Cap). }
 refine (Law _ _ _ _ FV (4*P n+13) Er (lin3xy3_ladder.visit_low n C j K F Odd Cap J On _ (Some gf) (lin3e776_enough.fee_enough (P n) _ _ (proj1 Ra0) (proj1 Eb) (proj1 Eg))) _ ltac:(lia) Pr).
 destruct (Z_le_gt_dec (150*charge (P n) (lowered (P n) j (lx (level n) C))) (3999*scale (P n))) as [W|W].
 - exact (read_word n C j _ _ gf K F Odd Cap J J2 On Eb Eg Pok W).
 - assert (J0:j=0). { destruct j as [|j];[reflexivity|exfalso]. pose proof (lin3xv7_three.rung_low (P n) (S j) _ Rg ltac:(lia) X3 Cap On ltac:(lia)). lia. }
   subst j. replace (lowered (P n) 0 (lx (level n) C)) with (lx (level n) C) in W by (unfold lin3xu2_core.lowered;cbn [lin3xu2_seed.raise];symmetry;apply Z.sub_0_r).
   assert (Hi:(15*charge (P n) (lx (level n) C)<=472*X n)%Z).
   { pose proof (lin3e774_residue.scaleS (P n)) as S1. assert (Sp:scale (S (P n-1))=scale (P n)) by (f_equal;lia). clear - On S1 Sp Big. unfold lin3xu2_core.onStrip in On. cbn [lin3xu2_seed.raise] in On.
     unfold lin3e775_seed.lowStart,lin3e772_index.chargeAt in *. change (4^Z.of_nat (P n))%Z with (scale (P n)). rewrite ?Sp,?S1 in On. lia. }
   unfold lin3e772_index.chargeAt in W,Hi,Lo. change (scale (P n)) with (X n) in W.
   assert (Ls:(lin3e775_seed.lowStart (P n) (lx (level n) C)<0)%Z) by (unfold lin3e775_seed.lowStart,lin3e772_index.chargeAt;change (scale (P n)) with (X n);pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (P n)) ltac:(lia) ltac:(lia));lia).
   destruct (lin3yb1_rest3.rest_num (P n) _ _ _ Ra0 Rg Ch (proj1 Eb) (proj1 (proj2 Eb)) (proj1 Eg) (proj1 (proj2 Eg)) X0 ltac:(pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (P n)) ltac:(lia) ltac:(lia));lia) Hi) as (Rf & Pos).
   assert (Rs:restOf (P n) (lx (level n) C) (train (P n) (lx (level n) (4*m+13)) (lx (level n) (4*m+14)))=Z.to_N (lin3yb1_rest3.rf (P n) (lx (level n) (4*m+13)) (lx (level n) (4*m+14)) (lx (level n) C))) by (rewrite rest_is by (exact Ls || lia);rewrite Rf;reflexivity).
   pose proof (lin3yb1_rest3.need_two (level n) m K ltac:(rewrite <-Hc;exact Ra) Dm) as Nd.
   destruct (rest_res n C _ _ K F Odd Cap J On Eb Eg Nd) as (Res & Up).
   destruct (lin3xw8b_num.pick7 (P n) _ ltac:(lia) Nd Res Up) as [T|[R|R]].
   + exfalso. rewrite Rs in T. exact (lin3yb1_rest3.no_thin (level n) m K ltac:(rewrite <-Hc;exact Ra) Dm _ Pos T).
   + exact (read_zero7 n C _ _ gf K F Odd Cap J On Pok R).
   + exact (read_take7 n C _ _ gf K F Odd Cap J On Pok R).
Qed.
