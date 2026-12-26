From BusyCoq Require Helper Individual62.
From L3 Require lin3b2_rle lin3c3_marker lin3e20_zone lin3e213_train lin3e214_end lin3e216_room lin3e221_loop lin3e223_place lin3e227_above lin3e227_room lin3e227_upper lin3e236_deposit lin3e236_fresh lin3e237_affine lin3e238_guard lin3e243_place lin3e244_cap lin3e255_tick lin3e25_body lin3e262_seed lin3e27_geo lin3e27_inv lin3e34_tr lin3e369_depth lin3e369_relay lin3e38_lvl lin3e38_up lin3e39_inst lin3e40_l3 lin3e41_cyc lin3e41_tow lin3e42_fast lin3e93_sweep.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3c3_marker lin3e27_geo lin3e27_inv.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_lvl lin3e39_inst lin3e227_upper lin3e255_tick lin3e223_place lin3e221_loop lin3e38_up lin3e369_relay lin3e369_depth lin3e227_above lin3e20_zone lin3e34_tr lin3e25_body lin3e216_room lin3e213_train lin3e227_room lin3e42_fast lin3e236_fresh lin3e236_deposit lin3e40_l3 lin3e237_affine lin3e238_guard.
Import ListNotations.
From L3 Require Import lin3e243_place lin3e244_cap lin3e214_end lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma seed_marked ka e v :
 3<=ka -> front3 ka+front3 ka+6<=e ->
 (p4 e<=Z.of_nat v)%Z -> pre3 ka (freshL [] v).
Proof.
 intros K J V. split;[apply TrGL_nil|].
 change (B0of (front3 ka) (M3K ka)<=Z.of_N (N.of_nat (v-2)))%Z.
 apply large_B0.
 - exact (regA_PL ka 2 K).
 - unfold M3K. change (PL ka 2) with (front3 ka).
   generalize (4^Z.of_nat (front3 ka))%Z. intro. lia.
 - set (P:=front3 ka) in *.
   assert (Q:S (S (S (S (S (S (P+P))))))<=e) by lia.
   pose proof (compare_p4 _ _ Q) as H.
   rewrite !fourS,p4plus in H. pose proof (four_pos P). nia.
Qed.
From L3 Require Import lin3e262_seed lin3e41_cyc lin3e27_geo lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque kapT lamT Pnx lin3e35_kap.PK InvL vL lin3e39_link.kapN lamNext lam2 lin3e38_k2.kap2K lin3e39_link.phiG lin3e39_link.Sh0G.
Lemma ready_for_clock ka w rs y r st :
 rs<>[] -> UpInv ka (freshL rs y) -> pre3 ka st ->
 synced ka (last rs 0) (Z.of_nat (y-2)) ->
 15*r=signed3 ka (last rs 0) (Z.of_nat (y-2)) ->
 aligned3 ka r st ->
 0<=vL lam3 (kap3K ka) r ->
 TInv (twoD ka w 3) [freshL rs y;st].
Proof.
 intros Ne U V Sync E (_ & C & B & H) F.
 split;[exact U|]. split.
 2:{ split.
     - exact V.
     - split;exact I. }
 rewrite lam3_eq,kap3K_eq,kapLv_unf in H,F.
 exists r. split.
 2:{ destruct (rsOf st);[exact I|exact H]. }
 refine (linkD_0 _ _ _ _ _ _ _ _ _ _ _ _ _ U Ne _).
 replace (Z.of_nat (y-2)) with (Z.of_N (N.of_nat (y-2))) in Sync,E by lia.
 split;[exact Sync|]. split;[exact E|]. split;[exact C|]. split;[exact B|exact F].
Qed.
Local Open Scope nat_scope.
Lemma install n irr k i t l Rt rs y v r c u :
 let ka:=level n in
 Fin r -> savedRear v r=den Rt 0inf ->
 rs<>[] -> pre3 ka (freshL [] v) -> allows3 ka u ->
 synced ka (last rs 0%Z) (Z.of_nat (y-2)) ->
 (15*u=signed3 ka (last rs 0%Z) (Z.of_nat (y-2)))%Z ->
 TowerBoth n irr k i t l Rt [root ka 0 0 0] [freshL rs y] c ->
 exists R, mk6 *> r=den R 0inf /\
 TowerBoth n irr k i t l R (twoD ka 3 3) [freshL rs y;freshL [] v] c.
Proof.
 intros ka F Rear Ne V G S0a Signed (T & Al & H).
 assert (FinR:Fin (mk6 *> r)) by (apply Fin_app;exact F).
 destruct FinR as (R & E).
 exists R. split;[exact E|].
 split.
 - exact (ready_for_clock ka 3 rs y u (freshL [] v) Ne (proj1 Al) V S0a Signed
     (conj V (proj1 G)) (proj2 (proj2 (proj1 G)))).
 - split;[exact Al|].
   assert (Tail:den Rt 0inf = denZ (front3 ka) [([N.of_nat (v-2)],None,None)] R).
   { rewrite denZ_cons,trailR_one,Nat2N.id. unfold savedRear in Rear.
     rewrite <-Rear,E. reflexivity. }
   change (RelayAt n irr k i t l (denZ (upperP ka) (zone ka (freshL rs y)) Rt) c) in H.
   change (RelayAt n irr k i t l (denZ (upperP ka) (zone ka (freshL rs y))
        (runsZ (front3 ka) [([N.of_nat (v-2)],None,None)] R)) c).
   unfold zone,freshL in *. cbn [zoneOf lvOf] in H |- *. rewrite denZ_cons in H |- *.
   cbn [runsA runsB runsZ] in H |- *.
   unfold denZ in Tail. rewrite Tail in H. exact H.
Qed.
