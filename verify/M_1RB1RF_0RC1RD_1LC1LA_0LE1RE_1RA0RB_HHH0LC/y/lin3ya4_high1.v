(* lin3ya4_high1, by hand (stage lin3ya4; after lin3xw8_cover.rest_facts, lin3xw8b_root.rung_read7, lin3ya4_occ1.cell_room, cell_take): THE COLLISION CELL OF ANY ROW, FOR BOTH REGISTERS.
   A tape cascadeBack P 0 y g over the older word (rung 0, price y at most AP): restRow = the rest of the fee behind the child word.
   cell_facts : its residue and size (what lin3xw8b_num.pick7 asks);  cell_read : when the rest holds the word with room, or a rung of the ladder takes it, the register (head digit x <= 1) reads the tape to KV, growth 4 P + 13;
   cell_reads : or the rest is in the thin set lin3xw8b_num.thin7.   No level, no cap, no width. *)
From L3 Require lin3xw8b_num lin3xw8b_read lin3xw8_pick lin3xx7_read lin3ya8_z_xu3_core lin3xu3_core lin3xs6_z_e714_reserve lin3xs6_z_f10_guard lin3e722_price lin3e724_tok lin3e271_full lin3f23_bottom lin3xu3_num lin3xt9_core.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3xs6_z_e714_reserve lin3xs6_z_f10_guard lin3ya8_z_xu3_core lin3xu3_core.
From L3 Require lin3xt9_core.
From L3 Require Import lin3r_rules lin3b2_rle lin3e9_unit lin3e20_zone lin3e35_kap lin3e41_tow lin3e221_loop lin3e223_place lin3e227_upper lin3e525_tick lin3e573_order lin3e659_bound lin3e671_law lin3e699_guard lin3e714_train.
From L3 Require Import lin3b1_jump lin3e35_hcr lin3e9_inv lin3e573_order lin3e668_law lin3e259_index lin3e257_measured lin3e227_upper lin3xv7_num.
From L3 Require Import lin3e774_residue lin3e775_walk lin3xu2_core lin3xu2_row lin3xu2_seed.
From L3 Require lin3f23_bottom lin3e723_intro lin3e722_price lin3e271_full lin3e42_fast lin3e39_sz.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ tollL AP KR shortCost shortToken LpN lin3e271_full.train_cost.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation rN := lin3e105_skel.rN.
Local Notation RegSz := lin3e38_sz.RegSz.
Local Notation ChSz := lin3e39_sz.ChSz.
Local Notation rOK := lin3xs6_z_f10_guard.rOK.
Local Notation frontX := lin3ya8_z_xu3_core.frontX.
Local Notation StepX := lin3xu3_core.StepX.
Local Notation margin := lin3xs6_z_e714_reserve.margin.
Local Notation train_cost := lin3e271_full.train_cost.
Definition restRow (P:nat) (y:Z) (g:N) : N := let '(_,(q,n,T,_)):=cascade P 0 y in Z.to_N (Z.of_N g-4-shortCost q n T).
Section Cell.
Variables (P h:nat) (y:Z).
Hypothesis RA : lin3e42_fast.RegA P.
Hypothesis M4 : P mod 4=0.
Hypothesis Y3 : (y mod 4=3)%Z.
Hypothesis H2 : 2<=h.
Hypothesis HP : h+0<P.
Hypothesis W : windowed P h y.
Hypothesis Y0 : (0<=y)%Z.
Hypothesis Cap : (y<=AP P)%Z.
Hypothesis Sl : exists e a b,lin3xt9_core.ddSlot P y e a b.
Hypothesis On : onStrip P 0 y.
Let Rg : RegSz P := proj1 RA.
Let Ch : ChSz P := proj1 (proj2 RA).
Lemma facts0 : ltac:(let t:=type of (lin3xx7_read.low_facts P h 0 y Rg Ch M4 Y3 H2 HP (Nat.le_0_l _) W Y0 Cap Sl On) in exact t).
Proof. exact (lin3xx7_read.low_facts P h 0 y Rg Ch M4 Y3 H2 HP (Nat.le_0_l _) W Y0 Cap Sl On). Qed.
Section Fee.
Variables b c : Z.
Hypothesis Eb : lin3e722_price.earlyPrice P b.
Hypothesis Ec : lin3e722_price.earlyPrice P c.
Local Notation g := (train_cost P b c).
Hypothesis Gu : (Z.of_N g<=64*p4 (Pnx P))%Z.
Theorem cell_facts : 512<=P /\ lin3xw8_pick.needR P=(8*Z.of_N (LpN (2*P+2))-6*Z.of_nat P-4)%Z /\
 ((0<Z.of_N (restRow P y g))%Z -> ((Z.of_N (restRow P y g)-lin3xw8_pick.needR P) mod 4=1)%Z) /\ (Z.of_N (restRow P y g)<=64*p4 (Pnx P))%Z.
Proof.
 pose proof (lin3e724_tok.gold P _ _ RA M4 Eb Ec) as (_ & F1). pose proof facts0 as Fa.
 pose proof (proj1 Rg) as B. pose proof (lin3xu3_num.need_form P Rg Ch) as Nd.
 pose proof (lin3e35_hcr.pow4_L (2*P+2)) as E. change (4^Z.of_nat (S (2*P+2)))%Z with (scale (S (2*P+2))) in E.
 assert (Sc:(scale (S (2*P+2))=64*(scale P*scale P))%Z) by (unfold scale;replace (Z.of_nat (S (2*P+2))) with (3+Z.of_nat P+Z.of_nat P)%Z by lia;rewrite !Z.pow_add_r by lia;change (4^3)%Z with 64%Z;ring).
 assert (Ne:lin3xw8_pick.needR P=(8*Z.of_N (LpN (2*P+2))-6*Z.of_nat P-4)%Z) by (unfold lin3xw8_pick.needR;lia).
 split;[lia|]. split;[exact Ne|].
 assert (Md:exists zz,Z.of_nat P=(4*zz)%Z). { pose proof M4 as Q. apply Nat.Lcm0.mod_divide in Q. destruct Q as [zz Ez]. exists (Z.of_nat zz). lia. }
 unfold restRow. destruct (cascade P 0 y) as [ws [[[q n] T] v]]. destruct Fa as (_ & _ & Q & _ & _ & _ & Cb & C4 & _).
 replace q with (P+(P-n)) by lia. set (cost:=shortCost (P+(P-n)) n T) in *. pose proof (lin3f27_link.p4_nonneg (Pnx P)) as N0.
 split.
 - intro Pos. rewrite Z2N.id in * by lia. destruct Md as (zz & Md). clear - F1 C4 Ne Md. lia.
 - destruct (Z_le_gt_dec 0 (Z.of_N g-4-cost)) as [H|H];[rewrite Z2N.id by exact H;lia|lia].
Qed.
Variable gf : N.
Hypothesis Pb : lin3e723_intro.priceB P gf.
Hypothesis Rb : lin3e723_intro.residueB P gf=3.
Local Notation old R := (cascadeBack P 0 y g (runsB P (Some gf) R)).
Section Read.
Variables (x:nat) (mg:Z).
Hypothesis X01 : x<=1.
Hypothesis R0 : rOK mg.
Hypothesis R1 : rOK (mg+1).
Definition readsX : Prop := forall q s,Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+4*P+13<=limit P -> frontX x mg P q s ->
 exists o l e,StepX x s o l e /\ margin (mg+1) (p4 (Pnx P)) lin3e93_sweep.KV x (q+4*P+13) 3 e /\ forall R,den (old R) 0inf=o (den R 0inf).
Theorem room_reads : lin3xw8b_num.room7 P (restRow P y g) 1 -> readsX.
Proof.
 intros Hr q s Y Lim Fr. pose proof facts0 as Fa. pose proof (proj1 Rg) as Big. unfold restRow in Hr. unfold cascadeBack.
 destruct (cascade P 0 y) as [ws [[[q0 n] T] v]]. destruct Fa as (Len & N & Q & All & Tk & T0 & _).
 assert (S1:exists o l e,StepX x s o l e /\ margin (mg+1) (p4 (Pnx P)) lin3e93_sweep.K1 (1-x) (q+2*P+6+x) 1 e /\
   forall R,den (trailRuns (dropped (ws++[v]) (shortToken q0 n T)) (shortTape g R q0 n T)) 0inf=o (den R 0inf)).
 { unfold dropped,shortTape. assert (Lm:length (List.map (fun m=>Z.to_N (m-2)) (List.app ws [v]))=1) by (rewrite length_map,length_app;cbn [length];lia).
   destruct (List.map (fun m=>Z.to_N (m-2)) (List.app ws [v])) as [|m0 ms] eqn:Em;[discriminate|].
   replace (q0+n+3) with (S (2*P+2)) by lia.
   exact (lin3xw8b_read.read_drop7 x mg P m0 ms (2*P+2) _ _ 1 q s X01 ltac:(lia) R0 R1 All Tk T0 eq_refl ltac:(rewrite Lm;lia) Hr Y Lim Fr). }
 destruct S1 as (o1 & l1 & e1 & S1 & M1 & D1).
 pose proof (lin3f27_link.limit_mono P (Pnx P) ltac:(unfold Pnx;lia)) as Lm.
 destruct (lin3ya8_z_xu3_core.lone_word (mg+1) P (1-x) (q+2*P+6+x) e1 gf ltac:(lia) ltac:(unfold lin3xs6_z_f10_guard.rOK in R1;lia) ltac:(lia) M4 Ch ltac:(unfold Pnx in Y;lia) ltac:(lia) Pb Rb M1) as (e & It & End).
 do 2 eexists. exists e. split;[exact (lin3xu3_core.StepX_trans _ _ _ _ _ _ _ _ S1 (lin3xu3_core.itemX x _ _ _ It))|]. split.
 - replace (1-(1-x)) with x in End by lia. replace (q+4*P+13) with (q+2*P+6+x+(1-x)+(2*P+3)+3) by lia. exact End.
 - intro X. rewrite D1,lin3f23_bottom.frozen_rear. reflexivity.
Qed.
Theorem take_reads : lin3xw8b_num.rung_takes P (restRow P y g) -> readsX.
Proof.
 intros (w & Wh & CB & Ew) q s Y Lim Fr. rewrite <-(N2Z.inj_mul 6) in Wh. pose proof facts0 as Fa. pose proof (proj1 Rg) as Big. unfold restRow in CB,Ew. unfold cascadeBack.
 destruct (cascade P 0 y) as [ws [[[q0 n] T] v]]. destruct Fa as (Len & N & Q & All & Tk & T0 & _).
 destruct ws as [|w0 ws];[|discriminate Len]. cbn [List.app List.map] in All. inversion_clear All as [|? ? Hm _].
 destruct (lin3xw8b_read.read_coll7 x mg P (Z.to_N (v-2)) (Z.to_N (shortToken q0 n T-2)) (Z.to_N (Z.of_N g-4-shortCost q0 n T)) gf w q s X01 ltac:(lia) M4 Ch
   R0 R1 Hm Tk T0 Wh CB Ew Pb Rb Y Lim Fr) as (o & l & e & S1 & Me & D).
 exists o,l,e. split;[exact S1|]. split;[exact Me|].
 intro X. unfold dropped,shortTape. cbn [List.app List.map]. replace (q0+n+3) with (2*P+3) by lia. exact (D X).
Qed.
Theorem cell_reads : lin3xw8b_num.thin7 P (restRow P y g) \/ readsX.
Proof.
 destruct cell_facts as (L & Ne & Res & Up). destruct (lin3xw8b_num.pick7 P _ L Ne Res Up) as [T|[R|R]];[left;exact T|right;exact (room_reads R)|right;exact (take_reads R)].
Qed.
End Read.
End Fee.
End Cell.
