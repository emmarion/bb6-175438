From L3 Require Import b2_to_e25_far2 e17_to_f74_low e184_to_e227_upper e224_to_e483_uniform e232_to_e493_land e235_to_e538_residue e239_to_e506_start
 e246_to_i25_sizes e27_to_e38_up e39_to_w08_pow.
From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3r_round lin3b1_jump lin3e9_unit lin3e9_inv.
Import lin3r_rules lin3r_round lin3b1_jump lin3b2_rle lin3e9_unit lin3e9_inv lin3e20_asc lin3e34_tr.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require lin3e41_tow.
Import lin3e223_place lin3e41_tow lin3e230_enter lin3e20_zone lin3e299_loose lin3e42_fast lin3e306_gap lin3e306_contact lin3e537_cross
 lin3e537_contact lin3e526_child lin3e277_balance lin3e276_trail lin3e258_forecast lin3e257_budget lin3e257_gate lin3e276_enter.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Fixpoint pending ds ss r s n l Rt dst C x v {struct ds} : Prop :=
 match ds,ss with
 | [],[]=>r=x /\ contact_info C x v /\
   dst=contact_at C x v (ls l (btoks [bigToken s n])) (den Rt 0inf)
 | d::tail,(rs,G,Some g,Some gf)::t=>
    let P:=dP d in let a:=outR d r (length rs) in
    let w:fields:=(length rs,G,Some g,Some gf) in
    exists Bs u m,
    left_labels P rs r s n Bs /\ ge2 Bs /\ measured_child P a g u m /\
    pending tail t (forecast d r w) u m (ls l (btoks Bs)) Rt dst C x v
 | _,_=>False
 end.
Definition drives P ds ss r C x v :=
 forall s n Y, (s<=2*LpN (S P))%N -> (Z.of_N Y-Z.of_N (bOf (S P) s)=r)%Z ->
 forall l Rt, exists dst,
 upAt P l s n Y (denZ P (zoneT ds ss [loose C v]) Rt) -[tm]->+ dst /\
 pending ds ss r s n l Rt dst C x v.
Lemma final_drive d x v :
 let C:=dP d in
 RegA C -> loneAdmission d x -> short_gap C v ->
 drives C [] [] x C x v.
Proof.
 intros C R F H s n Y L E l Rt.
 destruct (lone_contact d x s n Y v Rt l R F H L E) as [I A].
 eexists. exact (conj A (conj eq_refl (conj I eq_refl))).
Qed.
Theorem lift_drive d ds ss r rs G g gf C x v :
 let P:=dP d in let row:lst:=(rs,G,Some g,Some gf) in
 charged d r rs G g gf ->
 drives (Pnx P) ds ss (forecast d r (brief row)) C x v ->
 drives P (d::ds) (row::ss) r C x v.
Proof.
 intros P row B N s n Y S0 R l Rt.
 destruct (scan_child d r rs G g gf s n Y B S0 R)
   as (Bs & u & m & E & T & M & Run).
 destruct (child_arrival d r (length rs) G g gf u m (proj2 (proj2 (proj2 B))) M)
   as [A J].
 specialize (Run l (runsZ (Pnx P) (zoneT ds ss [loose C v]) Rt)).
 destruct (N u m _ A J (ls l (btoks Bs)) Rt) as (dst & U & V).
 exists dst. split;[exact (progress_trans _ _ _ _ Run U)|].
 exists Bs,u,m. exact (conj E (conj T (conj M V))).
Qed.
