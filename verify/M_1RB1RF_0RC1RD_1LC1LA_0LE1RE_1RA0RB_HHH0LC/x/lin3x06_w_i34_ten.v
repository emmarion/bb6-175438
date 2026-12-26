From L3 Require lin3e221_loop lin3e41_fin lin3e565_seed lin3h32_rows lin3i31_cert lin3i34_ten lin3x03_v_i34_line lin3x03_v_i34_ten lin3x06_base lin3x06_w_i27_life.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop.
Import ListNotations.
From L3 Require Import lin3e41_fin.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
From L3 Require Import lin3h32_rows lin3i31_cert.
Local Open Scope Z_scope.
Local Opaque lin3h22_values.amountAt.
From L3 Require Import lin3i34_ten.
Theorem line_ten n j kc jc kk h N :
 let ka:=level n in
 (9<=ka<=26)%nat -> (j<=38)%nat -> certW ka j -> (h+N+2<=52*4^(ka-6))%nat ->
 lin3x06_w_i27_life.lineOK n (d3K ka kc jc kk) (W2 ka) (208*4^(ka-6)+48) (104*4^(ka-6)+24) h N.
Proof.
 intros ka K J Cert H. pose proof (t_big ka ltac:(lia)) as T.
 assert (EL:ka=(n+4)%nat) by (unfold ka,level;lia).
 unfold lin3x06_w_i27_life.lineOK. fold ka. cbv zeta.
 split;[lia|]. split;[exact (lin3x06_base.young ka ltac:(lia))|]. split.
 { intros Q HQ. apply lin3x03_v_i34_line.room_wide;[lia|]. replace (n-2)%nat with (ka-6)%nat by lia.
   unfold lin3e565_seed.thirdDate in HQ. lia. }
 split.
 { apply lin3x03_v_i34_line.root_wide;[exact K|]. unfold lin3e565_seed.thirdDate. lia. }
 split;[reflexivity|]. split;[exact (lin3x03_v_i34_ten.two_wide ka j kc jc kk K J Cert)|]. lia.
Qed.
