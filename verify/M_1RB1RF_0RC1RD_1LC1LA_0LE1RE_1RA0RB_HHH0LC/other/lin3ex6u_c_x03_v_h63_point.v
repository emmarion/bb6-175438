From L3 Require lin3e15_ucls lin3e267_class lin3e270_range lin3e27_geo lin3e288_reserve lin3e302_pure lin3e305_room lin3e39_inst lin3e40_w4 lin3e41_tow lin3e525_tick lin3ex6_wave lin3ex6u_c_h42_mass lin3ex6u_c_h42_nine lin3ex6u_c_x03_v_h42_four lin3h17_e546_gate lin3h22_values lin3h30_ladder lin3h32_line lin3h36_four lin3h41_four lin3h41_mass lin3x17_row lin3x34_cap.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e288_reserve lin3h30_ladder lin3e39_inst lin3e302_pure lin3e27_geo lin3h17_e546_gate lin3e525_tick lin3h22_values.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation mass := (@massAt true).
Local Notation lad := (@ladder true).
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
From L3 Require Import lin3e302_pure lin3e15_ucls lin3h32_line.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
From L3 Require Import lin3e267_class lin3e270_range lin3h41_mass lin3h36_four lin3h41_four.
Local Open Scope Z_scope.
Local Notation RL := (@lin3h17_e546_gate.rootLimit true).
Local Notation descriptor := lin3e267_class.descriptor.
Local Notation span := lin3e270_range.span.
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation ladderG := lin3h32_line.ladderG.
Local Notation massG := lin3h32_line.massG.
Local Notation cfL := lin3h32_line.cfL.
Local Notation okG := lin3h32_line.okG.
Local Notation readyGap := lin3e525_tick.readyGap.
Local Notation rich := lin3e288_reserve.rich.
Theorem four_point ka w a b w' c0 x U3 K3 u rs G U' U5 K5 :
 let e:=e4 ka w in let e5:=lin3e267_class.d5K ka a b w' in let P:=dP e in let W:=W4 ka c0 in
 let W5:=factor P (lamT 2)*(cfL (lamT 2) u (length rs-1)*W) in
 (9<=ka<=ka)%nat -> RL ka (4*U'+24)%nat -> RL ka (4*(U'+9)+24)%nat ->
 rowRect e W x U3 K3 -> 0<=c0 -> (lin3x34_cap.deepUnit c0) ->
 ladderG e W u 0 rs -> (1<=length rs /\ 3*length rs<=2*u+3 /\ length rs+2<=u)%nat -> (u+4*U5+8<=U3)%nat -> (length rs+2*U5+4<=K3)%nat ->
 rich P G -> readyGap e (rs,G,None,None) -> (K5<=U5)%nat ->
 2^40*lamT 2^8*(1*(cfL (lamT 3) U5 K5*(cfL (lamT 2) u (length rs-1)*c0)))<=wt U' ->
 rowRect e5 W5 (xinR e x u rs G) U5 K5 /\
 (forall u1 k1 v B, (k1<=u1)%nat -> (u1<=U5)%nat -> (k1<=K5)%nat -> 1<=B ->
    2^40*lamT 2^8*(B*(cfL (lamT 3) u1 k1*(cfL (lamT 2) u (length rs-1)*c0)))<=wt U' ->
    massG e5 W5 (cfL (dlam e5) u1 k1) v ->
    1024*B*vL (dlam e5) (dkap e5) v<=(dlam e5-1)*(4^Z.of_nat P)^4).
Proof.
 intros e e5 P W W5 K HU HU9 RG C0 D0 L Hn HU3 HK3 Ri G0 HK5 Top. destruct Hn as (Hn1 & Hn2 & Dn). pose proof (conj Hn1 Hn2) as Hn.
 assert (K3':(3<=ka)%nat) by lia.
 pose proof (lin3e267_class.ch45_K ka (ka+9) (S (ka+9)) w a b w' K3') as (EP & EL & EK & ER). fold e e5 in EP,EL,EK,ER.
 pose proof (lam_low 2) as L2.
 assert (Hin:forall m, (m<=U5)%nat -> massG e5 W5 (dlam e5^Z.of_nat m) (xinR e x u rs G m)).
 { intros m Hm. exact (lin3ex6u_c_h42_mass.input_lawQ e W x U3 K3 RG e5 u rs G m EL EK L Hn ltac:(lia) ltac:(lia) Ri G0). }
 assert (Lo:4^Z.of_nat P<=xinR e x u rs G 0%nat).
 { exact (lin3ex6u_c_h42_nine.born_floor e W x U3 K3 u rs G RG (lin3e305_room.kap_all ka 2 K3') ltac:(change (dlo e) with (lin3e40_w4.lo4K ka);unfold lin3e40_w4.lo4K,RloG;lia)
      L Hn ltac:(lia) ltac:(lia) Ri G0). }
 split.
 - exact (proj1 (lin3ex6u_c_x03_v_h42_four.upper_rect ka w a b w' c0 (cfL (lamT 2) u (length rs-1)) _ U' U5 K5 1 K HU HU9 C0 (lin3ex6_wave.carried_four ka c0 u (length rs-1) ltac:(lia) D0 ltac:(lia) ltac:(lia)) (cf_pos _ _ _ L2) (Z.le_refl 1) HK5 Top Hin Lo)).
 - intros u1 k1 v B Hk Hu Hkk B1 TopB M.
   exact (proj2 (lin3ex6u_c_x03_v_h42_four.upper_rect ka w a b w' c0 (cfL (lamT 2) u (length rs-1)) _ U' u1 k1 B K HU HU9 C0 (lin3ex6_wave.carried_four ka c0 u (length rs-1) ltac:(lia) D0 ltac:(lia) ltac:(lia)) (cf_pos _ _ _ L2) B1 Hk TopB
     (fun m Hm => Hin m ltac:(lia)) Lo) u1 k1 v Hk (Nat.le_refl _) (Nat.le_refl _) M).
Qed.
