(* 9 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import b2_to_r6_sym c0_to_c0_closure c1_to_z09_cross c3_to_d28_climb d0_to_e12_ret d31_to_e16_pi d40_to_r20_jumpc e12_to_e17_bval
 e12_to_e40_clsx e16_to_e16_chk e17_to_f74_low e27_to_e28_merge e27_to_e38_up e27_to_xv8_fall e30_to_e40_chk e38_to_e772_index e40_to_e108_tow
 e503_to_e537_digit e505_to_e537_single m1_to_m2_reent.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e503_direct.
Import lin3t_round lin3b1_jump lin3r13_psi lin3s7_blk lin3e9_unit lin3e16_turn lin3e17_val lin3e17_valb lin3e27_merge lin3e28_free lin3e503_train
 lin3e503_merge.
Local Open Scope Z_scope.
Definition merge_test P D0 r := train_number P (S P) true (2*4^Z.of_nat (S P)-(D0+4*r)).
Theorem paid_test P s n G K r D0 :
 let q:=S P in
 (4<=P)%nat -> (s<=2*LpN q)%N -> (6<=G)%N ->
 D0=2*4^Z.of_nat (S P)-(K+Cw q true)+Z.of_N (6*LpN P-6) ->
 Z.of_N (bOf q s)+(6*Z.of_N (LpN P)-4-Z.of_N G)=K-4*r ->
 psi (FO q tE) (LpN q+1)-psi (FO q tE) 0+Z.of_nat (lin3s3_fdesc.usedEndF q t1)+
 Z.of_nat (cQ q)<Z.of_N (bOf q s) ->
 ((exists pe u x,mergeB q s n G (dtsN P)=Some (pe,u,x)) <-> merge_test P D0 r).
Proof.
 intros q H S0' A D B C.
 pose proof (bOf_psi q s S0') as E.
 destruct (rho_range q s S0' ltac:(clear - C E;lia)) as (H0 & I & J).
 unfold q. rewrite (merge_exact P s n G H).
 unfold full_merge,merge_test. cbv zeta. fold q. rewrite H0.
 replace (Z.of_N (bOf q s)+Cw q true-Z.of_N (G-2))
   with (2*4^Z.of_nat (S P)-(D0+4*r)) by (pose proof (LpN_pos P) as B0;clear - A B D B0;lia).
 split;[tauto|intro T;exact (conj (conj I J) (conj A T))].
Qed.
End lin3e503_direct.

Module lin3e522_land.
Import lin3k_phi lin3e9_unit lin3e15_inst lin3s7_blk lin3r20_jumpc lin3e15_psi lin3e15_ucls lin3e503_price lin3e516_unit lin3e522_four lin3e522_exact.
Local Open Scope nat_scope. Local Open Scope Z_scope. Local Open Scope N_scope.
Local Opaque lin3e38_k2.c2K lin3e38_k2.kap2K KR lin3e27_merge.OGc lin3e27_merge.PEc lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD.
Theorem upper_land_iff P r : (4<=P)%nat ->
 (LandG (ucz3 lin3k_phi.pA) P r <-> upper_land P r).
Proof.
 intro H. unfold upper_land. cbv zeta.
 split.
 - intros (u & hb & A & B & F & L & I & O & E).
   change (9*N.of_nat P+108+3<=r) in B.
   change (length (u++base3)=P) in L.
   change (okG (u++base3)) in I.
   change (Ev (u++base3)+(if hb then 4^Z.of_nat (S P) else 0)=Y1 P r)%Z in E.
   rewrite four_value in E by exact F.
   assert (Nf:NF (u++base3)) by (apply NF_app;split;[exact F|repeat constructor]).
   destruct (recover_word P _ _ hb Nf L E) as (C & M & D).
   destruct (four_join _ _ _ H M D) as [R W].
   rewrite W in I. split;[exact A|]. split;[lia|]. exact (conj C (conj R (proj1 (base_price _ _) I))).
 - intros (A & B & C & R & V).
   set (y:=Z.to_N (Y1 P r)) in *. set (u:=above_base y 4 (P-4)).
   pose proof (four_split y P H R) as E. fold u in E.
   assert (F:NF u) by (apply (NF_app_inv _ base3);rewrite <-E;apply NF_lowW).
   pose proof (proj2 (base_price _ _) V) as I. fold u in I.
   destruct (make_word _ _ C R) as [hb J]. fold y in J. rewrite E in J.
   exists u,hb. refine (conj A (conj _ (conj F (conj _ (conj I (conj (four_out _ F I) _)))))).
   + change (9*N.of_nat P+108+3<=r). lia.
   + change (length (u++base3)=P). rewrite <-E. apply lowW_length.
   + change (Ev (u++base3)+(if hb then 4^Z.of_nat (S P) else 0)=Y1 P r)%Z.
     rewrite four_value by exact F. exact J.
Qed.
End lin3e522_land.

Module lin3e525_pass.
Import lin3k_phi lin3e8_arith lin3e9_unit lin3e9_inv lin3e11_inv lin3e32_lv2 lin3e34_tr lin3e503_land lin3e15_cross lin3e15_inst lin3e15_ucls
 lin3e522_land.
Local Open Scope Z_scope.
Definition tested cl P lo M r rs :=
 Forall (fun x=>lo<=x<=M) rs /\
 Forall (fun x=>lo<=x<=M /\ LandG cl P (Z.to_N x)) (newL P r rs).
Lemma cross_every cl P lo M r gs G :
 (4<=P)%nat -> 0<=lo -> (4096<=G)%N -> Forall (fun x=>(4096<=x)%N) gs ->
 Forall (fun x=>lo<=x<=M /\ LandG cl P (Z.to_N x)) (trR (KR P) r (map gz gs)) ->
 CrossG [cl] P r (gs++[G]).
Proof.
 intros K L H B. revert r. induction B as [|g gs Hp _ IH];intros r T;
 cbn [map trR] in T;destruct (Forall_inv T) as ([D _] & A);
 split;[lia| |lia|];split;
 try (exists cl;split;[left;reflexivity|exact A]).
 - exact (conj H I).
 - split;[exact Hp|]. apply IH. exact (Forall_inv_tail T).
Qed.
Lemma tested_cross cl P lo M r rs G :
 (4<=P)%nat -> 0<=lo ->
 (forall x, lo<=x<=M -> 4100<=KR P+4-3*x) ->
 tested cl P lo M r rs -> (4096<=G)%N ->
 let l:=newL P r rs in
 CrossG [cl] P r (gapsOf P rs++[G]) /\
 trR (KR P) r (map gz (gapsOf P rs))=l /\
 rAt (KR P) r (map gz (gapsOf P rs))=last l 0 /\
 lo<=last l 0<=M /\
 removelast (trR (KR P) r (map gz (gapsOf P rs++[G])))=l /\
 rAt (KR P) r (map gz (gapsOf P rs++[G]))=gz G+4*last l 0-KR P.
Proof.
 intros K L F (B & T) H l.
 assert (E:map gz (gapsOf P rs)=map (gOut (KR P)) rs).
 { unfold gapsOf. rewrite map_map. apply map_ext_in. intros x X.
   apply Forall_forall with (x:=x) in B;[|exact X]. specialize (F x B).
   unfold gz,gOut. rewrite Z2N.id by lia. lia. }
 assert (Y:rAt (KR P) r (map gz (gapsOf P rs))=last l 0)
  by (rewrite E;unfold l,newL;symmetry;apply trR_last).
 split.
 - apply (cross_every cl P lo M);try assumption.
   + unfold gapsOf. rewrite Forall_map. eapply Forall_impl;[|exact B].
     intros x X. specialize (F x X). lia.
   + rewrite E. exact T.
 - split;[rewrite E;reflexivity|]. split;[exact Y|]. split.
   + assert (Ne:l<>[]) by (unfold l,newL;destruct rs;discriminate).
     exact (proj1 (Forall_last_ne _ 0 l T Ne)).
   + split;rewrite map_app;cbn [map].
     * rewrite lin3e11_inv.trR_snoc,E. reflexivity.
     * rewrite lin3e32_lv2.rAt_snoc,Y. reflexivity.
Qed.
Import lin3e524_pass lin3e505_cross.
Lemma lower_tested P lo M r rs : (4<=P)%nat -> legal P lo M r rs ->
 tested ucfz P lo M r rs.
Proof.
 intros H [B F]. split;[exact B|]. eapply Forall_impl;[|exact F].
 intros x [Y L]. split;[exact Y|]. apply LandP2_G,full_land_sound;[lia|exact L].
Qed.
Lemma higher_tested P lo M r rs : (4<=P)%nat -> allowedG P lo M r rs ->
 tested (ucz3 lin3k_phi.pA) P lo M r rs.
Proof.
 intros H [B F]. split;[exact B|]. eapply Forall_impl;[|exact F].
 intros x [Y L]. split;[exact Y|]. exact (proj2 (upper_land_iff _ _ H) L).
Qed.
End lin3e525_pass.

Module lin3e525_core.
Import lin3t_round lin3b1_jump lin3r13_psi lin3s7_blk lin3e8_arith lin3e9_unit lin3e9_inv lin3e16_turn lin3e17_val lin3e17_valb lin3e20_asc
 lin3e27_merge lin3e28_free lin3e32_val lin3e503_direct lin3e15_cross lin3e15_ucls lin3e40_cross lin3e40_lvg.
Local Open Scope Z_scope.
Section Direct.
Variable cl : ucl.
Hypothesis C : ClsOb cl.
Variable P : nat.
Hypothesis HP : (4 <= P)%nat.
Let q := S P.
Let PE := (2 * q + 2)%nat.
Let Pc := (2 * P + 3)%nat.
Let P' := (2 * Pc + 3)%nat.
Let A := (128 * 4 ^ Z.of_nat P)%Z.
Let L6 := (6 * lin3e0_fastphi.LpF P)%N.
Variables K D0 : Z.
Hypothesis HK : K = KR P.
Hypothesis HD : D0 = (2 * 4 ^ Z.of_nat (S P) - (K + Cw q true) + Z.of_N (6 * LpN P - 6))%Z.
Hypothesis Hhbc : (psi (FO q tE) (LpN q + 1) - psi (FO q tE) 0 + Z.of_nat (lin3s3_fdesc.usedEndF q t1) + Z.of_nat (cQ q)
                   + 96 + 4 ^ Z.of_nat P - D0 < K)%Z.
Lemma pattern_merge gs s n G : (s <= 2 * LpN (S P))%N ->
  CrossG [cl] P (Z.of_N G - Z.of_N (bOf (S P) s)) (gs ++ [L6]) ->
  let r := (Z.of_N G - Z.of_N (bOf (S P) s))%Z in
  let rl := rAt K r (map gz gs) in
  (0 <= D0 + 4 * rl <= 4 ^ Z.of_nat P)%Z -> merge_test P D0 rl ->
  exists Bs s1 n1 rhoE nE, Crosses P s n G (gs ++ [L6]) Bs s1 n1 (L6 - ue cl) /\
    mergeB (S P) s1 n1 (L6 - ue cl) (dtsN P) = Some (PE, rhoE, nE) /\
    (3 * Z.of_N rhoE + Z.of_N nE + 3 = (A + 1) * rl + OGc q K true)%Z /\
    (psi (FE PE tE) rhoE = A * rl + PEc q K true)%Z /\
    map Z.of_N (rev Bs) = Z.of_N (6 + 3 * s + n) :: map (fun x => K + 6 - 3 * x)%Z (removelast (trR K r (map gz gs))).
Proof.
  intros Hs HCZ r rl Hband Hres.
  destruct (merge_entry cl (proj1 C) (proj1 (proj2 C)) (proj2 (proj2 C)) P ltac:(lia) K D0 HK Hhbc gs s n G Hs HCZ Hband) as (Bs & s1 & n1 & HX & Hs1 & HG6 & Hb & EU & Hhb & EBl).
  fold r in Hb, EU, EBl. fold rl in Hb, EU. fold q in Hhb.
  destruct (proj2 (paid_test P s1 n1 (L6-ue cl) K rl D0 HP Hs1 HG6 HD Hb Hhb) Hres)
   as (PE1 & rhoE & nE & EM).
  assert (Ep:(q-1)%nat=P) by (unfold q;lia).
  assert (EW:mergeB q s1 n1 (L6-ue cl) (dtsN (q-1))=Some (PE1,rhoE,nE)) by (rewrite Ep;exact EM).
  assert (Hb':(Z.of_N (bOf q s1)+(6*Z.of_N (LpN (q-1))-4-Z.of_N (L6-ue cl))=K-4*rl)%Z)
    by (rewrite Ep;exact Hb).
  destruct (mergeG_bOf q s1 n1 (L6-ue cl) PE1 rhoE nE K rl EW Hb' EU) as (EP & OG & PEv).
  cbv zeta in OG,PEv. rewrite Ep in OG,PEv.
  pose proof (bOf_psi q s1 Hs1) as X0.
  destruct (rho_range q s1 Hs1 ltac:(clear - X0 Hhb;lia)) as (Hi & _).
  rewrite Hi in OG,PEv. subst PE1.
  exists Bs,s1,n1,rhoE,nE. split;[exact HX|]. split;[exact EM|].
  exact (conj OG (conj PEv EBl)).
Qed.
End Direct.
End lin3e525_core.

Module lin3e525_raw.
Import lin3t_round lin3b1_jump lin3m2_ahalf lin3r13_psi lin3e9_unit lin3e9_inv lin3e11_inv lin3e16_child lin3e19_cert lin3e20_zone lin3e27_merge
 lin3e27_law lin3e28_cert lin3e30_carry lin3e34_tr lin3e503_direct lin3e15_ucls lin3e40_cross lin3e40_lvg lin3e525_pass lin3e525_core.
Local Open Scope Z_scope.
Section BeforeAlignment.
Variable cl:ucl.
Variables (P h : nat) (c lam kap lo M : Z) (ent : bool) (k0 : nat) (D0 : Z).
Hypothesis HKc : LvG cl P h c lam kap lo M ent k0 D0.
Let q := S P.
Let PE := (2 * q + 2)%nat.
Let Pc := (2 * P + 3)%nat.
Let P' := (2 * Pc + 3)%nat.
Let A := 128 * 4 ^ Z.of_nat P.
Let L6 := (6 * lin3e0_fastphi.LpF P)%N.
Let K := KR P.
Let UKv := lin3d25_window.UoN P + lin3s6_kd.KdC P.
Let OG := OGc q K true.
Let PEv := PEc q K true.
Let MR := MRof P M.
Let HP : (2 <= P)%nat. Proof. exact (proj1 HKc). Qed.
Let Hlo0 : 0 <= lo. Proof. exact (proj1 (proj2 (proj2 (proj2 HKc)))). Qed.
Let Hgap : forall r, lo <= r <= M -> 4100 <= KR P + 4 - 3 * r. Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 HKc)))))). Qed.
Let HD : D0 = 2 * 4 ^ Z.of_nat (S P) - (K + Cw q true) + Z.of_N (6 * LpN P - 6).
Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HKc))))))). Qed.
Let Hhbc : psi (FO q tE) (LpN q + 1) - psi (FO q tE) 0 + Z.of_nat (lin3s3_fdesc.usedEndF q t1) + Z.of_nat (cQ q)
                   + 96 + 4 ^ Z.of_nat P - D0 < K.
Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HKc))))))))). Qed.
Let HD0 : 0 <= D0. Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HKc)))))))))). Qed.
Let HMb : D0 + 4 * M <= 4 ^ Z.of_nat P.
Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HKc))))))))))). Qed.
Let HKU : 0 <= K + UKv.
Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HKc))))))))))))). Qed.
Let HL6 : (4096 <= L6)%N.
Proof. exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HKc)))))))))))))). Qed.
Let Hcl : ClsOb cl. Proof. exact (proj1 (proj2 (proj2 HKc))). Qed.
Hypothesis P4 : (4<=P)%nat.
Let B0 := B0of P M.
Lemma var_merged r rs : tested cl P lo M r rs -> merge_test P D0 (last (newL P r rs) 0) ->
  crossed cl P lo M r rs L6 /\ merged cl P K r (last (newL P r rs) 0) (gapsOf P rs).
Proof.
  intros HC HM. pose proof (tested_cross cl P lo M r rs L6 P4 Hlo0 Hgap HC HL6) as X. split; [exact X|].
  destruct X as (C1 & _ & C5 & C7 & _). fold K in C5. intros s n G Hs Er. subst r. rewrite <- C5 in HM |- *.
  apply (pattern_merge cl Hcl P P4 K D0 eq_refl HD Hhbc (gapsOf P rs) s n G Hs C1); [|exact HM].
  rewrite C5. clear - HD0 HMb C7 Hlo0. lia.
Qed.
Theorem var_place X r rs Gx ob z : GI P M (rs, Gx, None, ob) -> tested cl P lo M r rs ->
  let l := newL P r rs in
  let g' := Z.to_N (gz Gx + 4 * last l 0 - K - UKv) in
  AscV P X r (lvOf P (rs, Gx, None, ob) :: z) (Z.to_N X) (lvOf P (l, L6, Some g', ob) :: z) /\
  GI P M (l, L6, Some g', ob).
Proof.
  intros HG HC. pose proof (GI_big P M _ _ _ HG) as HGx.
  exact (step_place cl P h c lam kap lo M ent k0 D0 HKc X r rs Gx ob z HG (tested_cross cl P lo M r rs Gx P4 Hlo0 Hgap HC ltac:(fold K UKv in HGx; clear - HGx HKU; lia))).
Qed.
Theorem var_merge X r rs g z : GI P M (rs, L6, Some g, None) -> tested cl P lo M r rs ->
  let l := newL P r rs in
  let rl := last l 0 in
  merge_test P D0 rl ->
  let own := Z.to_N ((A + 1) * rl + OG) in
  let gB := Z.to_N (Z.of_N g - 4 - (A * rl + PEv - psi (FE PE tE) 0) - Z.of_nat (cOv PE)) in
  AscV P X r (lvOf P (rs, L6, Some g, None) :: z) (Z.to_N X) (lvOf P (removelast l, own, None, Some gB) :: z) /\
  GI P M (removelast l, own, None, Some gB).
Proof.
  intros HG HC l rl HM. destruct (var_merged r rs HC HM) as [C1 CM]. exact (step_merge cl P h c lam kap lo M ent k0 D0 HKc X r rs g z HG C1 CM).
Qed.
Theorem var_carry_by X r rs g gf z Y1 z' : GI P M (rs, L6, Some g, Some gf) -> tested cl P lo M r rs ->
  let l := newL P r rs in
  let rl := last l 0 in
  merge_test P D0 rl ->
  let psiEd := A * rl + PEv in
  let Yz := psiEd - (Z.of_N g - 4) + (4 * Z.of_nat PE + 8) in
  child_ok P Yz ->
  let y := Z.of_N gf - Z.of_nat (debc Pc) - U16' P in
  0 <= y -> 0 <= U16' P ->
  let Psi15 := CD P - 30 * FF Pc * (psiEd - (Z.of_N g - 4)) in
  forall X2 b2 : Z,
  15 * (X2 - 6) = Psi15 + 15 * ((A + 1) * rl + OG - 3 - psiEd + (Z.of_N g - 4)) + 5 * (2 * FF Pc + 12 * Z.of_nat Pc + 55) ->
  15 * b2 = Psi15 - 15 * psi (FO P' tE) 0 + 15 * (Z.of_nat (lin3s3_fdesc.usedEndF P' t1) + Z.of_nat (cQ P')) ->
  AscV (Pnx P) X2 (y - b2) z Y1 z' -> B0 <= Z.of_N (Y1 - 2) ->
  AscV P X r (lvOf P (rs, L6, Some g, Some gf) :: z) (Z.to_N X) (lvOf P (removelast l, (Y1 - 2)%N, None, None) :: z') /\
  GI P M (removelast l, (Y1 - 2)%N, None, None).
Proof.
  intros HG HC l rl HM. destruct (var_merged r rs HC HM) as [C1 CM]. exact (step_carry cl P h c lam kap lo M ent k0 D0 HKc X r rs g gf z Y1 z' HG C1 CM).
Qed.
Theorem var_carry X r rs g gf z (kc0 jc kk : nat) Y1 z' : GI P M (rs, L6, Some g, Some gf) -> tested cl P lo M r rs ->
  debB Pc = true ->
  let l := newL P r rs in
  let rl := last l 0 in
  merge_test P D0 rl ->
  let psiEd := A * rl + PEv in
  let Yz := psiEd - (Z.of_N g - 4) + (4 * Z.of_nat PE + 8) in
  0 <= Yz -> 2 * Yz <= 5 * 4 ^ Z.of_nat PE ->
  winC PE kc0 jc kk (Z.to_N Yz mod 4 ^ N.of_nat (S jc)) = true ->
  let y := Z.of_N gf - Z.of_nat (debc Pc) - U16' P in
  0 <= y -> 0 <= U16' P ->
  let Psi15 := CD P - 30 * FF Pc * (psiEd - (Z.of_N g - 4)) in
  forall X2 b2 : Z,
  15 * (X2 - 6) = Psi15 + 15 * ((A + 1) * rl + OG - 3 - psiEd + (Z.of_N g - 4)) + 5 * (2 * FF Pc + 12 * Z.of_nat Pc + 55) ->
  15 * b2 = Psi15 - 15 * psi (FO P' tE) 0 + 15 * (Z.of_nat (lin3s3_fdesc.usedEndF P' t1) + Z.of_nat (cQ P')) ->
  AscV (Pnx P) X2 (y - b2) z Y1 z' -> B0 <= Z.of_N (Y1 - 2) ->
  AscV P X r (lvOf P (rs, L6, Some g, Some gf) :: z) (Z.to_N X) (lvOf P (removelast l, (Y1 - 2)%N, None, None) :: z') /\
  GI P M (removelast l, (Y1 - 2)%N, None, None).
Proof.
  intros HG HC Hd l rl HM psiEd Yz H0 H5 HW. exact (var_carry_by X r rs g gf z Y1 z' HG HC HM (cert_child P kc0 jc kk _ Hd H0 H5 HW)).
Qed.
End BeforeAlignment.
End lin3e525_raw.

Module lin3e522_pattern.
Import lin3t_round lin3b1_jump lin3r13_psi lin3s7_blk lin3e8_arith lin3e9_unit lin3e9_inv lin3e27_merge lin3e28_merge lin3e28_free lin3e15_ucls
 lin3e15_cross lin3e40_cross lin3e40_lvg lin3e503_direct.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque KR OGc PEc lin3e16_child.FF psi lin3e27_law.CD.
Section Useful.
Variable P : nat.
Hypothesis HP : (4 <= P)%nat.
Let q := S P.
Let PE := (2 * q + 2)%nat.
Let Pc := (2 * P + 3)%nat.
Let P' := (2 * Pc + 3)%nat.
Let A := (128 * 4 ^ Z.of_nat P)%Z.
Let L6 := (6 * lin3e0_fastphi.LpF P)%N.
Variables K D0 : Z.
Hypothesis HK : K = KR P.
Hypothesis HD : D0 = (2 * 4 ^ Z.of_nat (S P) - (K + Cw q true) + Z.of_N (6 * LpN P - 6))%Z.
Hypothesis Hhbc : (psi (FO q tE) (LpN q + 1) - psi (FO q tE) 0 + Z.of_nat (lin3s3_fdesc.usedEndF q t1) + Z.of_nat (cQ q)
                   + 96 + 4 ^ Z.of_nat P - D0 < K)%Z.
Lemma any_pattern cl k h c d : ClsOb cl ->
 (0<=d)%Z -> LandG cl P (Z.to_N d) -> (4096<=L6)%N ->
 (0<=D0+4*d<=4^Z.of_nat P)%Z -> (d mod 4^Z.of_nat (S h)=c)%Z ->
 mwin false P k h (Z.to_N ((D0+4*c) mod 4^Z.of_nat (S (S h))))=true ->
 merge_test P D0 d.
Proof.
 intros (OK & Run & Ecl) Pos Land Wide Hband Hres Win.
 set (G:=(Z.to_N d+bOf (S P) 0)%N).
 assert (E:(Z.of_N G-Z.of_N (bOf (S P) 0)=d)%Z) by (unfold G;(clear - HP Pos;lia)).
 assert (HCZ:CrossG [cl] P (Z.of_N G-Z.of_N (bOf (S P) 0)) ([]++[L6])).
 { rewrite E. split;[exact Pos|]. split;[exists cl;split;[left;reflexivity|exact Land]|exact (conj Wide I)]. }
 destruct (merge_entry cl OK Run Ecl P ltac:(lia) K D0 HK Hhbc [] 0 0 G (N.le_0_l _) HCZ ltac:(cbn [map rAt];rewrite E;exact Hband))
   as (Bs & s1 & n1 & _ & Hs1 & HG6 & Hb & EU & Hhb & _).
 cbn [map rAt] in Hb,EU. rewrite E in Hb,EU.
 apply (proj1 (paid_test P s1 n1 (L6-ue cl) K d D0 HP Hs1 HG6 HD Hb Hhb)).
 assert (B:(0<=2*4^Z.of_nat (S P)-(K+Cw q true)+Z.of_N (6*LpN P-6)+4*d<=4^Z.of_nat P)%Z)
   by (rewrite <-HD;exact Hband).
 rewrite HD in Win.
 destruct (mergeG_trail false P k h s1 n1 (L6-ue cl) K d c Hs1 HG6 Hb EU Hhb (band6 _ _ B) Hres Win)
    as (pe & u & m & M & _).
 exists pe,u,m. exact M.
Qed.
End Useful.
End lin3e522_pattern.

Module lin3e503_cert.
Import lin3t_round lin3b1_jump lin3r13_psi lin3s7_blk lin3e8_arith lin3e9_unit lin3e9_inv lin3e12_unit2 lin3e12_inv2 lin3e27_merge lin3e28_merge
 lin3e28_free lin3e32_lv2 lin3e503_direct.
Section Useful.
Variable P : nat.
Hypothesis HP : (4 <= P)%nat.
Let q := S P.
Let L6 := (6 * lin3e0_fastphi.LpF P)%N.
Variables K D0 : Z.
Hypothesis HK : K = KR P.
Hypothesis HD : D0 = (2 * 4 ^ Z.of_nat (S P) - (K + Cw q true) + Z.of_N (6 * LpN P - 6))%Z.
Hypothesis Hhbc : (psi (FO q tE) (LpN q + 1) - psi (FO q tE) 0 + Z.of_nat (lin3s3_fdesc.usedEndF q t1) + Z.of_nat (cQ q)
                   + 96 + 4 ^ Z.of_nat P - D0 < K)%Z.
Lemma from_certificate k h c d :
 (0<=d)%Z -> LandP2 P (Z.to_N d) -> (4096<=L6)%N ->
 (0<=D0+4*d<=4^Z.of_nat P)%Z -> (d mod 4^Z.of_nat (S h)=c)%Z ->
 mwin false P k h (Z.to_N ((D0+4*c) mod 4^Z.of_nat (S (S h))))=true ->
 merge_test P D0 d.
Proof.
 intros Pos Land. exact (lin3e522_pattern.any_pattern P HP K D0 HK HD Hhbc lin3e15_inst.ucfz k h c d lin3e40_lvg.ClsOb_cfz Pos (lin3e15_inst.LandP2_G P _ Land)).
Qed.
End Useful.
End lin3e503_cert.

Module lin3e522_tests.
Import lin3k_phi lin3e9_unit lin3e9_inv lin3e15_inst lin3e40_lvg lin3e522_pattern lin3e522_exact lin3e522_land lin3e503_direct.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e38_k2.c2K lin3e38_k2.kap2K KR lin3e27_merge.OGc lin3e27_merge.PEc lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD.
Lemma upper_tests P h c l k lo M D r :
 (4<=P)%nat -> LvG (ucz3 lin3k_phi.pA) P h c l k lo M false h D ->
 lo<=r<=M -> r mod mZ h=c ->
 upper_land P (Z.to_N r) /\ merge_test P D r.
Proof.
 intros H (_ & _ & Cl & L & Land & _ & E & W & B & D0 & U & _ & _ & _ & G) X R.
 pose proof (Land _ R X) as A.
 split;[exact (proj1 (upper_land_iff _ _ H) A)|].
 exact (any_pattern P H (KR P) D eq_refl E B _ h h c r Cl ltac:(clear - H L X;lia) A G ltac:(clear - D0 H L R U X;lia) R W).
Qed.
End lin3e522_tests.

Module lin3e538_tests.
Import lin3e9_inv lin3e503_direct lin3e537_single lin3e537_digit lin3e39_ncfz lin3e9_unit lin3e40_lvg lin3e522_pattern.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque btoks lin3r13_psi.psi.
Lemma next_tests P h c l k lo M D r :
 (4<=P)%nat -> LvG ucb3 P h c l k lo M false h D ->
 lo<=r<=M -> r mod mZ h=c ->
 single_land P (Z.to_N r) /\ merge_test P D r.
Proof.
 intros H (_ & _ & Cl & L & Land & _ & E & W & B & D0 & U & _ & _ & _ & G) X R.
 pose proof (Land _ R X) as A.
 split;[exact (proj1 (single_iff P (Z.to_N r) ltac:(lia)) A)|].
 exact (any_pattern P H (KR P) D eq_refl E B _ h h c r Cl ltac:(clear - H L X;lia) A G ltac:(clear - D0 H L R U X;lia) R W).
Qed.
End lin3e538_tests.
