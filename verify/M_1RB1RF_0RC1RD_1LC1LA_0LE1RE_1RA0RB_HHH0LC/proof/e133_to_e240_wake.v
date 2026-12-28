(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import e17_to_e54_endl e54_to_e90_res e93_to_e191_boundary e98_frz0_to_wake r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e133_frzb.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3e82_word lin3c1_entry lin3e51_wakef.
Lemma phiO_last p : 1 <= p -> phiO p (2 * Lp p - 1) = 2 :: 0 :: dg (blk p (Lp p - 2)) ++ [0].
Proof.
  intro Hp. pose proof (Lp_ge5 p Hp) as H5. unfold phiO.
  replace (2 * Lp p - 1 =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
  replace (2 * Lp p - 1 <=? Lp p) with false by (symmetry; apply Nat.leb_gt; lia).
  replace (2 * Lp p - 1 - Lp p - 1) with (Lp p - 2) by lia. reflexivity.
Qed.
Lemma fzr_dg p : 1 <= p -> fzr p = T0 :: enc (dg (blk p (Lp p - 2)) ++ [0]).
Proof.
  intro Hp. pose proof (fzr_eq p) as E. rewrite (phiO_last p Hp) in E.
  change (enc (2 :: 0 :: dg (blk p (Lp p - 2)) ++ [0])) with (Tp :: T1 :: T0 :: enc (dg (blk p (Lp p - 2)) ++ [0])) in E.
  injection E as E. exact E.
Qed.
Lemma vtail_cells lo (r : side) : lo <= 2 -> tc (tailOf lo) *> [S1]^^7 *> r = rs (enc [lo; 0; 0]) r.
Proof. intro H. destruct lo as [|[|[|lo]]]; [reflexivity|reflexivity|reflexivity|lia]. Qed.
Theorem frozen_V_g0_ident p Hd X r : 1 <= p -> X <> [] ->
  rs (regV Hd X) (tc (vtail X) *> fzB p r) = rs (regP Hd (X ++ pC :: pA :: blk p (Lp p - 2))) (tc tE *> r).
Proof.
  intros Hp HX. destruct (exists_last HX) as (X0 & x & ->).
  unfold regV, regP, vbody, vtail, fzB. rewrite removelast_snoc, last_snoc, (fzr_dg p Hp).
  assert (Hlo : plo x <= 2) by (destruct x; cbn; lia).
  rewrite (vtail_cells (plo x) _ Hlo).
  replace ((2 :: Hd) ++ dg ((X0 ++ [x]) ++ pC :: pA :: blk p (Lp p - 2)) ++ [0])
    with ((2 :: Hd ++ dg X0 ++ [phi_ x]) ++ [plo x; 0; 0] ++ [1; 0] ++ (dg (blk p (Lp p - 2)) ++ [0])).
  2:{ destruct x; rewrite !dg_app; cbn [dg pdig phi_ plo]; rewrite ?app_nil_r; cbn [app]; rewrite <- ?app_assoc; cbn [app]; rewrite <- ?app_assoc; cbn [app]; reflexivity. }
  rewrite !enc_app, !rs_app. change (T1 :: T0 :: enc (dg (blk p (Lp p - 2))) ++ enc [0]) with (enc [1; 0] ++ enc (dg (blk p (Lp p - 2))) ++ enc [0]).
  rewrite !rs_app. reflexivity.
Qed.
End lin3e133_frzb.

Module lin3e240_wake.
Import lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3e51_wakef lin3e82_word lin3e93_frz lin3e98_frz0 lin3e93_sweep lin3zg_touch lin3e107_cfold.
Definition wakeCost q := 4*(mf q+1)+32*q+8.
Definition wakeF q I := (-2*I-4+4*p4 q)%Z.
(* The first contact rewrites the word into a train and an end.
   Count the outstanding suffix on the same side of the balance
   until the second step consumes it. *)
Definition before_word s (obj:side->side) n (beh:side->side) m a :=
 forall W G, Rep s W G -> forall l t r, exists X H u, Rep a X H /\
 cfgS s W l t ([S0]^^(N.to_nat G) *> obj r) -[tm]->*
 cfgS a X l u ([S0]^^(N.to_nat H) *> beh r) /\
 u+clS a X+N.to_nat H+m=t+clS s W+N.to_nat G+n.
Lemma finish_word s obj n beh m a b :
 before_word s obj n beh m a -> StepOKC a beh m b -> StepOKC s obj n b.
Proof.
 intros Start Finish W G R l t r.
 destruct (Start W G R l t r) as (X & H & u & A & P & C).
 destruct (Finish X H A l u r) as (Y & I & v & B & Q & D).
 exists Y,I,v. exact (conj B (conj (evstep_trans _ _ _ _ P Q) (eq_trans D C))).
Qed.

Definition wake_step Hd q I p := turnE Hd q I (Z.of_N (6*LpN p)) 8 12 16.
Lemma wake_word p Y far beh Mo Mb Hd q I a :
 Wakes Y far beh (6*Lp p) ->
 (forall r,[S1]^^7 *> rs (T1::Y) (far r)=Mo *> r) ->
 (forall r,beh r=Mb *> r) ->
 wake_step Hd q I p=Some a ->
 before_word (KE,Hd,q,I) (fun r=>[S1]^^7 *> rs (T1::Y) (far r))
   (length Mo) beh (length Mb) a.
Proof.
 intros Run Start Rest E. unfold wake_step in E. rewrite room_Z in E.
 refine (land_step KE Hd q I KE (6*Lp p) _ _ _ _ _ Start Rest _).
 refine (turn_lands Hd q I _ 8 12 16 _ _ _ _ _ _
   (touch_wakes (bres I) Y far beh (6*Lp p) ltac:(destruct (bres_spec I);lia) Run) E).
 all:destruct (bres I) as [|[|b]];cbn [oE];lia.
Qed.
Lemma wake_plain p Hd q I g a :
 1<=p -> wake_step Hd q I p=Some a ->
 before_word (KE,Hd,q,I) (fun r=>fzB p ([S0]^^(Nfz p+g) *> r))
   (length (fzBL p (Nfz p+g))) (fbehind p g) (length (fbL p g)) a.
Proof.
 intro P. exact (wake_word p _ _ _ _ _ Hd q I a
   (frozen_wakes p _ g P (frz_room0 p)) (fzB_L p _) (fbehind_L p g)).
Qed.
Definition waking q I := (KE,[],q,I):sst.
Definition wakeV q p I := (wakeF q I-Z.of_nat (6*Lp p))%Z.
Definition awake q p I : sst := (KE,[0],q,wakeV q p I).
Lemma wake_paid q p I :
 1<=q -> (8<=I)%Z -> wakeCost q<=6*Lp p -> (0<=wakeV q p I)%Z ->
 wake_step [] q I p=Some (awake q p I).
Proof.
 intros Q L C A. unfold wakeV,wakeF,wakeCost in *.
 destruct (bres_spec I) as (_ & _ & D).
 unfold wake_step,turnE,lval. rewrite room_Z,mf_Z. cbn [hv].
 repeat match goal with |- context[(?x <=? ?y)%Z] =>
   rewrite (proj2 (Z.leb_le x y) ltac:(lia)) end;reflexivity.
Qed.
End lin3e240_wake.
