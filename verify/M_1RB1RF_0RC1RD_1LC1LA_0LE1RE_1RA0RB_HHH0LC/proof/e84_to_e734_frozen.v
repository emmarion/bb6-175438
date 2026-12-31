(* 9 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3b1_jump lin3e105_skel lin3e35_kap lin3e51_vbf lin3e93_sweep lin3e476_step lin3e707_cost.
From L3 Require Import d0_to_e18_cycle e107_to_e472_return e111_conv_to_int e112_to_e216_room e131_to_f79_base e134_to_i06_rear e17_to_e54_endl
 e38_to_e239_charge e478_to_e478_gen e74_to_e96_ind e93_to_e191_boundary e98_to_e106_ev.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e401_scale.
Local Open Scope N_scope. Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition far_scale z p :=
 10<=p /\ z<=3*p /\ p+7<=z.
End lin3e401_scale.

Module lin3e608_fold.
Import lin3e93_sweep lin3e96_ind lin3e107_cfold.
Local Open Scope nat_scope.
Definition counted m s W G n obj :=
 cfgS s W (Lpin m) n ([S0]^^(N.to_nat G) *> obj 0inf).
Definition mass s W G n len := n+clS s W+N.to_nat G+len.
End lin3e608_fold.


Module lin3e727_six.
Import lin3e714_reserve lin3e93_sweep.
Local Open Scope nat_scope.
Definition initialK (f:bool) := if f then K1 else KE.
Definition initialH (f:bool) := if f then 0 else 1.
Definition funding r f P q b := margin r (p4 P) (initialK f) (initialH f) q b.
End lin3e727_six.

Module lin3e740_train.
Import lin3e111_marg lin3e714_train lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 BQ.
Definition trainRoom P q p :=
 128<=p /\ p+2<=P /\ q+p+5<=limit p.

End lin3e740_train.

Module lin3e739_pay.
Import lin3e20_zone lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4.
Definition looseBand P g := (p4 P<=Z.of_N g<=p4 (PEof P))%Z.
End lin3e739_pay.

Module lin3e723_word.
Import lin3b1_jump lin3e35_kap lin3e39_sz lin3e51_wakef lin3e98_real lin3e123_tg lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4.
Lemma cell_shift p :
 1<=p -> kapG 1 (S p)=N.of_nat (S p) -> kapG 2 p=N.of_nat p.
Proof.
 intros L H. pose proof (LpN_lin p).
 change (kapG 1 (1+p)=N.of_nat (S p)) in H.
 rewrite kapG_split in H by lia.
 change (1+kapG 2 p=N.of_nat (S p))%N in H. lia.
Qed.
Theorem child_length P : ChSz P -> fzOK (2*P+3).
Proof.
 intro H. set (p:=2*P+3).
 assert (A:1<=p) by (unfold p;lia).
 assert (E:kapG 1 (S p)=N.of_nat (S p)).
 { replace (S p) with (2*P+4) by (unfold p;lia). exact (proj1 (proj2 (proj2 H))). }
 pose proof (cell_shift p A E) as B. pose proof (LpN_lin p) as D. rewrite LpN_eq in D.
 pose proof (fz_cells p ltac:(lia)) as V. unfold fzOK. rewrite fzcl_eq. lia.
Qed.
End lin3e723_word.

Module lin3e723_intro.
Import lin3e20_zone lin3e51_vbf lin3e105_skel lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4.
Definition frozenCost P := bneedV (2*P+3).
Definition priceB P g :=
 (p4 (Pnx P)<=Z.of_N g-Z.of_N (frozenCost P)<=64*p4 (Pnx P))%Z.
Definition residueB P g := rN (g-frozenCost P)%N.
End lin3e723_intro.

Module lin3e757_bound.
Import lin3e93_sweep lin3e107_cfold lin3e216_room.
Local Open Scope nat_scope.
Local Opaque p4.
Definition span s W G a := a+clS s W+N.to_nat G.

(* The original span and the suffix length leave room for two units
   of register value. *)
Lemma total_room e a len q u :
 q<=u -> u+5<=e -> (Z.of_nat a<=p4 (e-5))%Z -> (Z.of_nat len<=p4 q)%Z ->
 (Z.of_nat (a+len)+2*p4 (S u)<=p4 (e-3))%Z.
Proof.
 intros Q U A B.
 pose proof (compare_p4 q u Q).
 pose proof (compare_p4 u (e-5) ltac:(lia)). pose proof (four_pos u).
 replace (e-3) with (S (S (e-5))) by lia. rewrite !fourS. lia.
Qed.
End lin3e757_bound.

Module lin3e758_meter.
(* The meter of the metered routes: the cells passed so far, with the potential of the length law (lin3f79_pot.Law).  A step keeps it because it obeys that law. *)
Import lin3e107_cfold lin3e727_six lin3e757_bound lin3f79_pot lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4.
Definition meter M s W G a : Prop := (Z.of_nat (span s W G a)+16*ivS s<=M+Phi s)%Z.
Lemma meter_start M s W G a : Rep s W G -> (Z.of_nat (span s W G a)<=M)%Z -> meter M s W G a.
Proof.
 intros V U. unfold meter. pose proof (phi_ge s) as P. destruct s as [[[k hd] q] I].
 destruct (rep_up _ _ _ _ _ _ V) as [_ B]. pose proof (lin3e93_sweep.four_pos q). cbn [ivS szS] in *. lia.
Qed.
Lemma meter_move M s W G a t Y F v n :
 meter M s W G a -> Law s n t -> v+clS t Y+N.to_nat F=a+clS s W+N.to_nat G+n -> meter M t Y F v.
Proof. unfold meter,Law,span. intros H B E. rewrite E,Nat2Z.inj_add. lia. Qed.
Lemma funded_low b f P q r s : (1<=b)%Z -> funding b f P q r s -> szS s=q /\ (-4*p4 q<=ivS s)%Z.
Proof.
 intros B F. destruct (lin3xs6_rel.margin_window b (p4 P) (initialK f) (initialH f) q r s
   B ltac:(pose proof (lin3e93_sweep.four_pos P);lia) F) as (hd & I & -> & _ & _ & Win & _).
 split;[reflexivity|]. cbn [ivS]. lia.
Qed.
End lin3e758_meter.
