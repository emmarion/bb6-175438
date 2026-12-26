From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e105_skel lin3e131_foldw lin3e136_foldv lin3e17_val lin3e20_zone lin3e227_upper lin3e299_loose lin3e51_sweepv lin3e525_tick lin3e572_start lin3e608_fold lin3e727_object lin3e727_six lin3e731_render lin3e739_pay lin3e93_sweep lin3e96_ind lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e17_val lin3e20_zone lin3e51_sweepv lin3e96_ind lin3e105_skel lin3e608_fold lin3e93_sweep.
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
From L3 Require Import lin3e727_object lin3e136_foldv lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque Aword Bword.
From L3 Require Import lin3e739_pay lin3e572_start lin3e299_loose lin3e227_upper lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent runsZ.
Definition atRear n r P q b R c :=
 exists s W G t, funding r false P q b s /\ Rep s W G /\ c=counted n s W G t (den R).
Theorem read_loose n r P q u R c :
 let g:=Z.to_N (u-tollL P) in
 looseRoom r P q -> looseBand P g ->
 scanning n r true P q (runsZ P (singleton P u) R) c ->
 exists dst,c -[tm]->* dst /\ atRear n (r+1) (PEof P) (q+P+3) (rN g) R dst.
Proof.
 intros g Room Band (s & W & G & t & H & A & ->).
 destruct (pay_last r P q s g Room Band H) as (a & O & F).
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
   as (W1 & G1 & t1 & Rep0 & Path & _).
 unfold counted. cbn [singleton loose runsZ trailRuns runsB den]. rewrite Aword_exact.
 eexists. split;[exact Path|]. exists a,W1,G1,t1. exact (conj F (conj Rep0 eq_refl)).
Qed.
