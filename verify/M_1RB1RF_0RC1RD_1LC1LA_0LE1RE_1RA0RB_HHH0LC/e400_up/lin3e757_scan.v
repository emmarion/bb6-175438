From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e105_skel lin3e131_foldw lin3e136_foldv lin3e17_val lin3e20_zone lin3e213_train lin3e216_room lin3e227_upper lin3e299_loose lin3e38_lvk lin3e51_sweepv lin3e525_tick lin3e572_start lin3e608_fold lin3e707_train lin3e727_six lin3e731_render lin3e739_pay lin3e757_bound lin3e93_sweep lin3e96_ind lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e17_val lin3e20_zone lin3e51_sweepv lin3e96_ind lin3e105_skel lin3e608_fold lin3e707_train lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 lin3e111_marg.BQ.
From L3 Require Import lin3e131_foldw lin3e136_foldv lin3e731_render lin3e727_six lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX vmk vend.
From L3 Require Import lin3e227_upper lin3e525_tick lin3e136_foldv lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e257_div.token lin3e570_row.rowPrice lin3e271_full.train_cost p4.
From L3 Require Import lin3e136_foldv lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque Aword Bword.
From L3 Require Import lin3e739_pay lin3e572_start lin3e299_loose lin3e227_upper lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent runsZ.
From L3 Require Import lin3e213_train lin3e216_room lin3e38_lvk lin3e707_train lin3e757_bound lin3e136_foldv lin3e93_sweep.
Local Open Scope nat_scope.
Definition cappedScan (M:Z) n b f P q R c :=
 exists s W G t, funding b f P q 3 s /\ Rep s W G /\
 c=counted n s W G t (den R) /\ (Z.of_nat (span s W G t)<=M)%Z.
Lemma loose_price P g :
 128<=P -> looseBand P g ->
 (Z.of_nat (ilenV [VW (WM (sixGap P));Aword P g])<=70*p4 (PEof P))%Z.
Proof.
 intros L [_ U]. destruct P as [|P];[lia|].
 change (Z.of_nat (6+N.to_nat (sixGap (S P))+(trainMass (S P)+(15+N.to_nat g)+0))<=70*p4 (PEof (S P)))%Z.
 pose proof (six_bound (S P) (PEof (S P)) ltac:(unfold PEof;lia)).
 pose proof (mass_formula (S P)).
 pose proof (compare_p4 (S P) (PEof (S P)) ltac:(unfold PEof;lia)).
 pose proof (p4_lin (S P) ltac:(lia)) as J. rewrite <-p4_eq in J. unfold sixGap. lia.
Qed.
Theorem loose_cap e n P q u R c :
 let g:=Z.to_N (u-tollL P) in
 PEof P+10<=e -> looseRoom 15 P q -> looseBand P g ->
 cappedScan (p4 (e-6)) n 15 true P q (runsZ P (singleton P u) R) c ->
 exists dst,c -[tm]->* dst /\ measuredRear e n (PEof P) (q+P+3) (rN g) R dst.
Proof.
 intros g Scale Room Band (s & W & G & t & H & A & -> & Cap).
 destruct (pay_last 15 P q s g Room Band H) as (a & O & F).
 assert (V:vsweepV s [VW (WM (sixGap P));Aword P g]=Some a).
 { destruct P as [|P];[unfold looseRoom in Room;lia|].
   change (match vmk s (sixGap (S P)) with
   | Some u => match vobj u (OA (dtsN (S P)) g) with
       | Some v => Some v | None => None end
   | None => None end = Some a).
   cbn [vobj vtrain] in O.
   destruct (vmk s (sixGap (S P))) as [z|];[|discriminate].
   change (vobj z (OA (dtsN (S P)) g)=Some a) in O. rewrite O. reflexivity. }
 destruct (sweep_lawCV _ _ _ V W G A (Lpin n) t (den R 0inf))
   as (W1 & G1 & t1 & Rep0 & Path & Eq).
 unfold counted. cbn [singleton loose runsZ trailRuns runsB den]. rewrite Aword_exact.
 eexists. split;[exact Path|]. exists a,W1,G1,t1. split;[exact F|]. split;[exact Rep0|]. split;[reflexivity|].
 unfold span in *. rewrite Eq,Nat2Z.inj_add.
 pose proof (loose_price P g (proj1 (proj2 Room)) Band).
 pose proof (compare_p4 (S (S (S (S (PEof P))))) (e-6) ltac:(lia)) as J.
 rewrite !fourS in J. replace (e-5) with (S (e-6)) by lia. rewrite fourS. lia.
Qed.
