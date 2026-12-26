(* lin3xs6_z_v11_loose: lin3v11_loose WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3v11_loose. *)
From BusyCoq Require TM.
From L3 Require lin3b2_rle lin3e105_skel lin3e131_foldw lin3e136_foldv lin3e17_val lin3e20_zone lin3e227_upper lin3e299_loose lin3e51_sweepv lin3e525_tick lin3e572_start lin3e707_cost lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3e727_six lin3xs6_z_e727_six lin3e731_render lin3e739_pay lin3e93_sweep lin3i03_meter lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e17_val lin3e20_zone lin3e51_sweepv lin3e105_skel lin3e707_cost lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e131_foldw lin3e136_foldv lin3e731_render lin3e727_six lin3xs6_z_e727_six lin3e93_sweep.
From L3 Require Import lin3e227_upper lin3e525_tick lin3e136_foldv lin3e93_sweep.
From L3 Require Import lin3e136_foldv lin3e93_sweep.
From L3 Require Import lin3e739_pay lin3e572_start lin3e299_loose lin3e227_upper lin3e93_sweep.
From L3 Require Import lin3i03_meter.
From L3 Require lin3xs6_rel.
From L3 Require Import lin3v11_loose.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX vmk vend.
Local Open Scope nat_scope.
Local Opaque lin3e257_div.token lin3e570_row.rowPrice lin3e271_full.train_cost p4.
Local Open Scope nat_scope.
Local Opaque Aword Bword.
Local Open Scope nat_scope.
Local Transparent runsZ.
Definition looseRoomG (r:Z) P q :=
 (1<=r<=r)%Z /\ 128<=P /\ P+132+Z.to_nat (r-536870912)<=q /\ q+P+1<=limit P.
Lemma raise_boundG r P q :
 (1<=r<=r)%Z -> 128<=P -> P+132+Z.to_nat (r-536870912)<=q -> lin3xs6_rel.liftR r (p4 (PEof P)) (q+P+1).
Proof. intros (R & _) L Q. apply lin3xs6_rel.liftR_ok;[exact R|unfold PEof;lia]. Qed.
Lemma pay_lastG r P q s g :
 looseRoomG r P q -> looseBand P g -> funding r true P q 3 s ->
 exists d,vobj s (OA (sixGap P::dtsN P) g)=Some d /\
 funding (r+1) false (PEof P) (q+P+3) (rN g) d.
Proof.
 intros ([Pos V] & L & Q & U) [G B] H.
 pose proof (raise_boundG r P q (conj Pos V) L Q) as A.
 destruct (whole_train r true P q s Pos L ltac:(lia) U H) as (a & T & D).
 pose proof (small_cost P _ L U) as S0.
 pose proof (big_price P L) as Y.
 pose proof (lift_reserve r (p4 P) (p4 (PEof P)) K1 0 (q+P+1) 2 a Pos
   ltac:(lia) ltac:(lia) A D) as E.
 destruct (bank_end (r+1) (p4 (PEof P)) K1 0 (q+P+1) a g KE 1 (2+(q+P+1))
   ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(discriminate) E ltac:(lia) ltac:(lia) eq_refl)
    as (d & O & F).
 exists d. replace (q+P+3) with (2+(q+P+1)) by lia.
 split;[cbn [vobj];rewrite T;exact O|exact F].
Qed.
Theorem met_read_looseG M n r P q u (R:list run) c :
 let g:=Z.to_N (u-tollL P) in
 looseRoomG r P q -> looseBand P g ->
 metAt M n (fun s=>funding r true P q 3 s) (den (runsZ P (singleton P u) R)) c ->
 exists dst,c -[tm]->* dst /\ metAt M n (fun s=>funding (r+1) false (PEof P) (q+P+3) (rN g) s) (den R) dst.
Proof.
 intros g Room Band At.
 refine (met_step M n _ _ _ (den R) c _ At).
 intros s H.
 destruct (pay_lastG r P q s g Room Band H) as (a & O & F).
 assert (V:vsweepV s [VW (WM (sixGap P));Aword P g]=Some a).
 { destruct P as [|P];[unfold looseRoomG in Room;lia|].
   change (match vmk s (sixGap (S P)) with
   | Some u => match vobj u (OA (dtsN (S P)) g) with
       | Some v => Some v | None => None end
   | None => None end = Some a).
   cbn [vobj vtrain] in O.
   destruct (vmk s (sixGap (S P))) as [z|];[|discriminate].
   change (vobj z (OA (dtsN (S P)) g)=Some a) in O. rewrite O. reflexivity. }
 do 2 eexists. exists a. split;[exact (sweepM_lawCV _ _ _ V)|]. split;[exact F|].
 cbn [singleton loose runsZ trailRuns runsB den]. rewrite Aword_exact. reflexivity.
Qed.
