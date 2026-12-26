From L3 Require lin3e267_class lin3e267_law lin3e270_range lin3e302_pure lin3e302_slope lin3e39_inst lin3e39_ncfz lin3e40_w3 lin3e40_x lin3e41_tow lin3e42_fast lin3e93_sweep lin3ex6_wave lin3h22_values lin3h30_ladder lin3h32_line lin3h36_four lin3x17_row lin3x34_cap.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e93_sweep lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e42_fast lin3h30_ladder lin3e39_inst lin3e302_pure lin3h22_values.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation mass := (@massAt true).
Local Notation lad := (@ladder true).
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
From L3 Require Import lin3e302_slope lin3e302_pure lin3e42_fast lin3e39_ncfz lin3h32_line.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
From L3 Require Import lin3e267_law.
From Coq Require Import Znumtheory.
From L3 Require Import lin3e40_w3 lin3e40_x lin3e39_inst lin3e267_class lin3e270_range lin3ex6_wave.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation okG := lin3h32_line.okG.
Local Notation massG := lin3h32_line.massG.
Local Notation cfL := lin3h32_line.cfL.
Local Notation descriptor := lin3e267_class.descriptor.
Local Notation residue := lin3e267_law.residue.
Local Notation sizeAt := lin3e270_range.sizeAt.
Local Notation factor := lin3e302_pure.factor.
Local Notation spread := lin3e302_slope.spread.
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
Theorem four_rect ka h0 kc jc kk c0 u0 k0 x U K : (6<=ka)%nat -> lin3x34_cap.deepUnit c0 -> (3*k0<=2*u0+2)%nat -> (k0<=u0)%nat ->
 let e:=descriptor ka 2 ucf3A h0 kc jc kk in let W:=factor (sizeAt ka 1) (lamT 2)*(cfL (lamT 2) u0 k0*lin3h36_four.W4 ka c0) in LvD e -> 0<=W ->
 (forall u,(u<=U)%nat -> massG e W (dlam e^Z.of_nat u) (x u)) ->
 (forall u k v,(3*k<=2*u+2)%nat -> (u<=U)%nat -> (k<=K)%nat -> massG e W (cfL (dlam e) u k) v -> dlo e<=v<=dM e) ->
 lin3x17_row.rowRect e W x U K.
Proof.
 intros Ka Du H1 H2 e W. exact (carried_rect ka 2 ucf3A h0 kc jc kk W x U K Ka ltac:(lia) (or_introl (conj eq_refl eq_refl)) (carried_four ka c0 u0 k0 Ka Du H1 H2)).
Qed.
