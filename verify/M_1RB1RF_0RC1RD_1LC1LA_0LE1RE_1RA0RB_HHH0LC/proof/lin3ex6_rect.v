From L3 Require Import e237_to_xx0_contact e37_to_e127_toti e39_to_e311_floor e39_to_w48_pow e445_to_i49_final e595_to_e595_mass ex6_to_ex6_wave
 h17_to_x17_mark.
From Coq Require Import Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require lin3e93_sweep.
Import lin3e41_tow lin3e42_fast lin3e39_ncfz lin3h32_line lin3e267_law.
Local Open Scope nat_scope.
From Coq Require Import Znumtheory.
From L3 Require lin3e267_class.
Import lin3e40_w3 lin3e40_x lin3e267_class lin3e270_range lin3ex6_wave.
Import ListNotations.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation massG := lin3h32_line.massG.
Local Notation cfL := lin3h32_line.cfL.
Local Notation descriptor := lin3e267_class.descriptor.
Local Notation sizeAt := lin3e270_range.sizeAt.
Theorem carried_rect ka i cl h0 kc jc kk W x U K : (6<=ka)%nat -> (2<=i<=200+ka)%nat -> (i=2%nat /\ cl=ucf3A \/ (3<=i)%nat /\ cl=ucb3) -> carried ka i W ->
 let e:=descriptor ka i cl h0 kc jc kk in LvD e -> 0<=W ->
 (forall u,(u<=U)%nat -> massG e W (dlam e^Z.of_nat u) (x u)) ->
 (forall u k v,(3*k<=2*u+2)%nat -> (u<=U)%nat -> (k<=K)%nat -> massG e W (cfL (dlam e) u k) v -> dlo e<=v<=dM e) ->
 lin3x17_row.rowRect e W x U K.
Proof.
 intros Ka I Cl Cr e HD HW Hin Bd. pose proof (sizes_grow ka i) as Sg. pose proof (P3_ka ka ltac:(lia)) as P3.
 split;[exact HD|]. split;[exact (regA_PL ka _ ltac:(lia))|]. split;[change (4<=sizeAt ka i)%nat;unfold sizeAt in *;lia|]. split;[exact (lam_low (S i))|].
 split;[exact HW|]. split;[exact Hin|]. split.
 - intros u k v H1 H2 H3 M. exact (carried_ok ka i cl h0 kc jc kk W u k v Ka I Cl Cr H1 ltac:(lia) M (Bd u k v H1 H2 H3 M)).
 - intros u k b c d H1 Mb Mc Y. exact (carried_hit ka i cl h0 kc jc kk W u k b c d Ka I Cr H1 ltac:(lia) Mb Mc Y).
Qed.
