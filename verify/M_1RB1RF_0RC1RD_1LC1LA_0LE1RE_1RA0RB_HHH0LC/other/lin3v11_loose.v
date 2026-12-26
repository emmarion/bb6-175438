From BusyCoq Require TM.
From L3 Require lin3b2_rle lin3e105_skel lin3e131_foldw lin3e136_foldv lin3e17_val lin3e20_zone lin3e227_upper lin3e299_loose lin3e51_sweepv lin3e525_tick lin3e572_start lin3e707_cost lin3e714_reserve lin3e714_step lin3e714_train lin3e727_six lin3e731_render lin3e739_pay lin3e93_sweep lin3i03_meter lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e17_val lin3e20_zone lin3e51_sweepv lin3e105_skel lin3e707_cost lin3e714_reserve lin3e714_step lin3e714_train lin3e93_sweep.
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
From L3 Require Import lin3i03_meter.
Definition looseRoomG (r:Z) P q :=
 (1<=r<=1073741824)%Z /\ 128<=P /\ P+132<=q /\ q+P+1<=limit P.
Lemma raise_boundG r P q :
 (1<=r<=1073741824)%Z -> 128<=P -> P+132<=q ->
 (r*(r+1)*(256*p4 (PEof P))<=2*p4 (q+P+1))%Z.
Proof.
 intros D L Q.
 assert (B:(0<p4 (PEof P))%Z) by (rewrite p4_eq;apply Z.pow_pos_nonneg;lia).
 assert (E:(1208925819614629174706176*p4 (PEof P)<=p4 (q+P+1))%Z).
 { change 1208925819614629174706176%Z with (4^40)%Z. rewrite !p4_eq,<-Z.pow_add_r by lia.
   apply Z.pow_le_mono_r;[lia|]. unfold PEof. lia. }
 assert (A0:(r*(r+1)<=1073741824*1073741825)%Z) by (apply Z.mul_le_mono_nonneg;lia).
 assert (A:(r*(r+1)*256<=2*1208925819614629174706176)%Z) by lia.
 pose proof (Z.mul_le_mono_nonneg_r _ _ (p4 (PEof P)) ltac:(lia) A) as U.
 rewrite Z.mul_assoc. lia.
Qed.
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
