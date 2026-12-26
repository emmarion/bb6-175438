From L3 Require lin3e221_loop lin3e41_fin lin3e565_seed lin3ex6u_c_x03_v_i34_line lin3ex6u_c_x03_v_i34_ten lin3ex6u_c_x06_w_i27_life lin3h17_e546_gate lin3h22_values lin3h30_ladder lin3h32_rows lin3i34_ten lin3x03_pay lin3x17_row lin3x21_open.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop.
Import ListNotations.
From L3 Require Import lin3h30_ladder lin3h17_e546_gate lin3h22_values lin3e41_fin.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation mass := (@massAt true).
Local Notation lad := (@ladder true).
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
From L3 Require Import lin3h32_rows.
Local Open Scope Z_scope.
Local Notation RL := (@lin3h17_e546_gate.rootLimit true).
Local Open Scope Z_scope.
Local Notation rowRect := lin3x17_row.rowRect.
Local Opaque lin3h22_values.amountAt.
From L3 Require Import lin3i34_ten.
Local Notation matureLine := lin3x03_pay.anyLevel.
Theorem line_ten n j kc jc kk h N :
 let ka:=level n in
 (9<=ka<=ka)%nat -> lin3x21_open.anyWidth j -> lin3x21_open.anyCert ka j -> (h+N+2<=52*4^(ka-6))%nat ->
 lin3ex6u_c_x06_w_i27_life.lineOK n (d3K ka kc jc kk) (W2 ka) (208*4^(ka-6)+48) (104*4^(ka-6)+24) h N.
Proof.
 intros ka K J Cert H. pose proof (t_big ka ltac:(lia)) as T.
 assert (EL:ka=(n+4)%nat) by (unfold ka,level;lia).
 unfold lin3ex6u_c_x06_w_i27_life.lineOK. fold ka. cbv zeta.
 split;[lia|]. split.
 { intros Q HQ. apply lin3ex6u_c_x03_v_i34_line.room_wide;[lia|]. replace (n-2)%nat with (ka-6)%nat by lia.
   unfold lin3e565_seed.thirdDate in HQ. lia. }
 split.
 { apply lin3ex6u_c_x03_v_i34_line.root_wide;[exact K|]. unfold lin3e565_seed.thirdDate. lia. }
 split;[reflexivity|]. split;[exact (lin3ex6u_c_x03_v_i34_ten.two_wide ka j kc jc kk K J Cert)|]. lia.
Qed.
