(* 4 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require TM.
From L3 Require Import b2_to_e25_far2 e101_to_e121_lev e105_to_e707_train e111_to_e612_bound e126_to_e402_gate e131_to_f44_vnil e138_to_e758_atom
 e232_to_e493_land e33_to_e115_p10 e395_to_e761_measure e448_to_f23_slots e477_to_f03_head e491_to_e706_join e51_to_e111_item e51_to_e93_frz
 e55_to_e63_step e683_to_e758_ice e687_to_x04_spent e714_to_x04_gap e72_to_e76_stop e74_to_e196_spill e78_to_e79_pop e79_to_e455_front e82_to_e456_cap
 e84_to_e714_step e84_to_zq_form e89_to_e701_range e93_to_e612_life e98_to_e130_ind h94_to_x28_fser.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e758_meter.
Import lin3e107_cfold lin3e683_rank lin3e111_conv lin3e213_train lin3e216_room lin3e758_cash lin3e758_cost lin3e111_marg lin3e714_reserve lin3e727_six
 lin3e608_fold lin3e757_bound lin3e136_foldv lin3b2_rle lin3e758_law lin3e123_tg lin3e93_sweep.
Local Opaque p4 rank vmk vtrain vend lin3e126_foldz.vendV lin3e131_foldw.vfrzW lin3e133_foldv.vfrzV.
Definition meter M s W G a :=
 (Z.of_nat (span s W G a)+delta s<=M+8192*cash s)%Z.
Lemma meter_start M s W G a :
 Rep s W G -> (Z.of_nat (span s W G a)<=M)%Z -> meter M s W G a.
Proof.
 intros V U. assert (A:valid s) by (exists W,G;exact V).
 pose proof (initial_cap _ A). pose proof (cash_pos s). unfold meter. lia.
Qed.
Lemma meter_move M s W G a t Y F v n :
 meter M s W G a -> expense s n t ->
 v+clS t Y+N.to_nat F=a+clS s W+N.to_nat G+n -> meter M t Y F v.
Proof. unfold meter,expense,span. intros H B E. rewrite E,Nat2Z.inj_add. lia. Qed.
Lemma funded_low b f P q r s :
 (1<=b)%Z -> funding b f P q r s ->
 rank s=q+2 /\ (-4*p4 q<=delta s)%Z.
Proof.
 destruct s as [[[k hd] u] I]. intros B F. destruct (lin3xs6_rel.marginF_cap _ _ _ _ _ _ _ B F) as [(-> & _ & -> & _) (m & H & U)].
 assert (Z0:(0<=m)%Z).
 { assert (Y:(0<zl (initialK f,hd,q,I))%Z).
   { pose proof (p4_pos q). destruct hd;cbn [zl];lia. }
   assert (J:(0<=keep (initialK f) (p4 P))%Z) by
     (unfold keep;pose proof (p4_pos P);destruct (isV (initialK f));lia).
   nia. }
 split;[destruct f;reflexivity|]. cbn [delta snd].
 pose proof (p4_pos q). destruct hd as [|i [|j tail]];cbn [Mg] in H;try contradiction.
 - lia.
 - destruct H as [L H]. destruct i as [|[|i]];try lia.
Qed.
End lin3e758_meter.

Module lin3e760_fold.
Import List lin3e82_word lin3e96_ind lin3e36_res lin3e112_join lin3e137_cnt lin3e130_ind lin3e63_step lin3e109_cst lin3e72_ind lin3e206_single
 lin3e608_fold lin3e331_read lin3e92_inv lin3r_rules lin3e221_loop lin3e108_l1s lin3e37_lean lin3e79_pop lin3e368_origin lin3e451_pairs lin3e478_moves
 lin3e705_end lin3e330_five lin3e706_join lin3e706_shape lin3e706_single lin3e332_append lin3e758_meter lin3e395_join lin3e395_band lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition metFold m b t g R dst :=
 let G:=Z.to_N (lin3e109_cst.hOf (S m+2) (nnL m) mod 4) in
 exists X n, Rep (sEA m b) X G /\
 dst=counted m (sEA m b) X G n (incoming m t g R) /\
 meter (initial_width m b) (sEA m b) X G n.
Theorem met_singleton_fold m Fb0 n Gx R cf :
 Nat.even m=true -> expOK (i0K (S m+2)+(nnL m-2)) (n+1) ->
 single m Fb0 n Gx [] R cf ->
 exists dst,cf -[tm]->+ dst /\ metFold m Fb0 n Gx R dst.
Proof.
 intros Em E (Hn1 & HI).
 set (m0:=S m). set (l:=seqL m). set (ka:=(m0+2)%nat).
 set (nn:=(lin3e63_step.kOf l-i0K ka-1)%nat).
 destruct (measured_join m Fb0 n Gx [] R cf Em Hn1 HI) as (X & n1 & A0 & A1 & A2 & Eq & A3).
 fold m0 l ka nn in A1,A2,A3.
 assert (J:nnL m=nn) by (unfold nnL;rewrite Em;reflexivity).
 fold m0 ka in E. rewrite J in E.
 rewrite (lead_ok ka nn n Gx R ltac:(unfold ka;lia) E) in A3.
 set (h:=lin3e109_cst.hOf ka nn) in *.
 assert (Hm4 : 0 <= h mod 4 < 4) by (apply Z.mod_pos_bound; lia).
 assert (HR : Rep (sEA m Fb0) X (Z.to_N (h mod 4))).
 { unfold Rep, sEA. fold m0 l ka nn. cbv zeta. fold h. split; [intro E0; subst X; discriminate A1|]. split; [exact A1|].
   split; [reflexivity|]. unfold Eh. cbn [hv]. clear - A2 Hm4 h ka l m0 nn;lia. }
 eexists. split;[exact A3|].
 unfold metFold,incoming. rewrite J. fold m0 ka h.
 exists X,(N.to_nat n1). split;[exact HR|]. split.
 2: { apply meter_start;[exact HR|]. unfold lin3e757_bound.span.
      rewrite (measured_width m Fb0 X n1 (h mod 4) A1 (proj1 Hm4) Eq). lia. }
 unfold counted,sEA. cbn [cfgS]. fold m0 l ka nn h.
 rewrite (endE1 X _ _ _ _ A0 A1),N2Nat.id.
 replace (N.to_nat (Z.to_N (h mod 4))) with (Z.to_nat (h mod 4)) by (clear - Hm4 h;lia). reflexivity.
Qed.
Local Open Scope nat_scope.
End lin3e760_fold.

Module lin3e760_motion.
Import lin3e107_sweep lin3e107_cfold lin3e126_foldz lin3e131_foldw lin3e51_sweepv lin3e758_cash lin3e758_cost lin3e758_law lin3e758_meter
 lin3e714_unit lin3e136_foldv lin3e93_sweep.
Local Opaque p4 lin3e683_rank.rank vmk vtrain vend vendV vfrzW lin3e133_foldv.vfrzV.
Lemma full_cost s gs y d : valid s -> vobj s (OA gs y)=Some d ->
 expense s (olen [OA gs y]) d.
Proof.
 intros H E. rewrite <-olenZ_O,<-ilenW_O,<-ilenV_W.
 apply sweep_cost;[exact H|]. apply vsweepV_W,vsweepZ_W,vsweepX_Z.
 cbn [vsweepX vobjX]. rewrite E. reflexivity.
Qed.
End lin3e760_motion.

Module lin3i03_fold.
Import List lin3r_rules lin3e221_loop lin3e36_res lin3e108_l1s lin3e137_cnt lin3e368_origin lin3e451_pairs lin3e96_ind lin3e330_five lin3h94_tail
 lin3e79_pop lin3h94_fold lin3e760_fold.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem met_final_foldO o n Fb h a t g R c :
 let m:=S n in let k:=level n in
 Nat.even m=true -> leftCountO o m=1 ->
 firstIndex o h=i0K k+a -> 2*h+4<=cntA m o ->
 tailAtO o n (Lres m Fb) h a t g R c ->
 exists dst,c -[tm]->+ dst /\
  metFold m Fb (tailSeedO o m+1) (trlG k g (finalPlanO o n h)) (rearRunsO o n h a t g R) dst.
Proof.
 intros m k E One I N Start. unfold tailAtO in Start. cbv zeta in Start.
 pose proof (terminal_indexO o n h a I N One) as Z.
 pose proof (final_expO o m E One) as Exp. cbv zeta in Exp.
 fold m in Z. fold k m in Start. rewrite Z,One in Start.
 unfold residual in Start. cbn [seq map] in Start.
 rewrite (proj1 (lin3e79_pop.chk_shift k (nnL m) ltac:(unfold k,level;lia))) in Start.
 pose proof (retain_single m Fb (tailSeedO o m+1) (trlG k g (finalPlanO o n h))
   (rearRunsO o n h a t g R) c E ltac:(lia) Start) as H.
 exact (met_singleton_fold m Fb (tailSeedO o m+1) _ _ _ E Exp H).
Qed.
End lin3i03_fold.
