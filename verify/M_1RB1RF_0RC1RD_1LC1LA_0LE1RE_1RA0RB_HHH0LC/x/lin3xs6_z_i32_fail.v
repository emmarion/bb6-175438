(* lin3xs6_z_i32_fail: lin3i32_fail WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3i32_fail. *)
From BusyCoq Require TM.
From L3 Require lin3e216_room lin3e221_loop lin3e223_place lin3e227_relay lin3e233_mark lin3e233_train lin3e249_guard lin3e279_rows lin3e281_clear lin3e41_tow lin3e582_path lin3e626_kind lin3e714_reserve lin3xs6_z_e714_reserve lin3e93_sweep lin3f07_parent lin3f83_class lin3h05_origin lin3h09_side lin3h12_token lin3h13_zone lin3h23_blank lin3xs6_z_h23_blank lin3h25_failb lin3h26_three lin3xs6_z_h26_three lin3h29_fail lin3h61_band lin3h61_kind lin3h62_rows lin3h62_tband lin3r_rules.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3f07_parent lin3e221_loop lin3e93_sweep lin3e227_relay lin3h05_origin lin3h09_side lin3e582_path lin3e233_mark lin3e233_train lin3e41_tow lin3e281_clear lin3e279_rows lin3h13_zone.
Import ListNotations.
From L3 Require Import lin3e223_place lin3e216_room.
From L3 Require Import lin3i32_fail.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Notation z3 := lin3e233_train.z3.
Local Open Scope nat_scope.
Local Notation shortPath := lin3e582_path.shortPath.
Local Notation child_size := lin3e279_rows.child_size.
Local Notation cleared := lin3e281_clear.cleared.
Local Notation scales3 := lin3e233_mark.scales3.
Local Notation scales5 := lin3e249_guard.scales5.
Local Notation KVk := lin3e93_sweep.KV.
Local Notation KEk := lin3e93_sweep.KE.
Local Notation K1k := lin3e93_sweep.K1.
Local Notation farK := lin3h61_kind.farK.
Local Notation kindCase := lin3h62_rows.kindCase.
Theorem fail_shortK n Fb Q d ds row t c p b v r0 X kd hd bb st :
 let ka:=level n in let rr:=balanceAt ka (17+8*Q) (2+2*Q) in
 let j:=child_size (d::ds) in let f:=3+z3 j p in let e1:=2+v+f in
 let zone:=fun a=>zoneT (d::ds) (cleared (d::ds) (row::t) rr a) [] in
 3<=ka -> dP d=upperP ka -> scales3 j p -> scales5 f v ->
 (2*p4 p<=Z.of_nat b /\ Z.of_nat b<p4 (z3 j p))%Z ->
 (Q<first_dateO true ka -> 1<=Q) -> roomAtO true n Q ->
 shortPath d ds row t rr ->
 lin3xs6_z_e714_reserve.margin r0 X kd hd (S v) bb st -> lin3f83_class.kinds8 kd hd ->
 irrFar n Fb true (S (S p)) b (lin3f07_parent.endTail st) Q (zoneT (d::ds) (row::t) []) c ->
 exists sk pk tt (a:N) dst, (2<=a)%N /\ (p4 tt<=Z.of_N a<=11*p4 tt)%Z /\ c -[tm]->+ dst /\
  farK n Fb sk pk (S Q) (zone a) dst /\ kindCase kd sk pk tt e1.
Proof.
 intros ka rr j f e1 zone K3 E Sc K5 Band Young Room St Mg Kn Far.
 assert (V1:2<=S v) by (destruct K5 as ((V10 & _) & _);clear - V10;lia).
 assert (Cap:lin3h12_token.capT (d::ds) (row::t) rr)
   by exact (lin3h13_zone.short_cap ka K3 ds d row t rr 1 (eq_trans E (lin3h13_zone.upper_row ka)) St).
 assert (Band2:(2*p4 p<=Z.of_nat b<=p4 (z3 j p))%Z) by (clear - Band;lia).
 destruct (lin3xs6_z_h26_three.exit_fail_three n Fb Q d ds row t c p b v r0 X kd hd bb st E Sc K5 Band
   Young Room St Mg Kn Far) as [(EK & _)|[(EK & _)|(EK & _)]];subst kd.
 - destruct (lin3xs6_z_h23_blank.tail_table9 r0 X KVk hd (S v) bb st 0 V1 Mg Kn) as [(_ & _ & Tl)|[(D0 & _)|(D0 & _)]];try discriminate.
   rewrite Tl in Far.
   pose proof (lin3h61_band.exit_fail_V2 n Fb Q d ds row t c p b v E Sc K5 Band2 Young Room St Cap Far) as B2.
   cbv zeta in B2. fold ka rr j in B2. fold f in B2.
   destruct B2 as (a & dst & A2 & BdV & RunE & A).
   destruct (lin3h61_band.band_grid _ _ BdV) as (tt & Tr & Bt).
   exists lin3e626_kind.PlainB,(v+f),tt,a,dst. split;[exact A2|]. split;[exact Bt|]. split;[exact RunE|].
   split;[exact (lin3h61_kind.blank_plain n Fb (v+f) _ _ _ A)|].
   left. unfold e1. clear - Tr. repeat split;lia.
 - destruct (lin3xs6_z_h23_blank.tail_table9 r0 X KEk hd (S v) bb st 0 V1 Mg Kn) as [(D0 & _)|[(D0 & _)|(_ & _ & Tl)]];try discriminate.
   rewrite Tl in Far.
   pose proof (lin3h29_fail.exit_fail_B2 n Fb Q d ds row t c p b v E Sc K5 Band2 Young Room St Cap Far) as B2.
   cbv zeta in B2. fold ka rr j in B2. fold f in B2. rewrite (lin3h25_failb.final_size f v) in B2. fold e1 in B2.
   destruct B2 as (y & dst & Bd & RunE & A).
   exists lin3e626_kind.DeathTrain,(v+f),e1,(N.of_nat y),dst.
   pose proof (lin3e216_room.compare_p4 1 e1 ltac:(unfold e1;clear;lia)) as C1. change (p4 1) with 4%Z in C1.
   split;[clear - C1 Bd;lia|]. split;[rewrite nat_N_Z;exact Bd|]. split;[exact RunE|].
   split;[exact (lin3h61_kind.blank_death n Fb (v+f) _ _ _ A)|].
   right. left. unfold e1. clear. repeat split;lia.
 - destruct (lin3xs6_z_h23_blank.tail_table9 r0 X K1k hd (S v) bb st 0 V1 Mg Kn) as [(D0 & _)|[(_ & _ & Tl)|(D0 & _)]];try discriminate.
   rewrite Tl in Far.
   pose proof (lin3h62_tband.exit_fail_K1b n Fb Q d ds row t c p b v 0 E Sc K5
     ltac:(clear - Band;unfold j in Band;lia) Young Room St Cap Far) as B2.
   cbv zeta in B2. fold ka rr j in B2. fold f in B2.
   destruct B2 as (w & dst & Bd & RunE & A).
   exists lin3e626_kind.FrozenV,e1,(e1+1),(N.of_nat (w+2)),dst.
   split;[clear;lia|]. split.
   { rewrite nat_N_Z. unfold lin3h62_tband.bandT in Bd. replace (e1+1) with (v+f+3) by (unfold e1;clear;lia). exact Bd. }
   split;[exact RunE|]. split;[exact A|].
   right. right. repeat split;reflexivity.
Qed.
