From BusyCoq Require BB62 Helper.
From L3 Require lin3e1b_fastphi2.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim7 lin3s7_blk lin3e9_unit lin3e15_ucls lin3e15_cross lin3s10_lm lin3s11_tape lin3s11_frame lin3s14_ltape lin3e11_left.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Definition landW (A : Z) (c : ucl) (P : nat) (r : N) : option (list ps * bool) :=
  let Y := (A - 4 * Z.of_N (r / 4) + uD c)%Z in let Yn := Z.to_N Y in let w := lowW Yn P in
  let k := (P - length (uvi c))%nat in let u := firstn k w in
  if (r mod 4 =? ub c) && (RloG c P <=? r) && (0 <=? Y)%Z && (Yn mod 4 =? 0) && (Yn <? 2 * 4 ^ N.of_nat (S P)) &&
     pseq (skipn k w) (map unfz (uvi c)) && isS (okGS (u ++ uvi c)) && isS (okGS (u ++ uvo c))
  then Some (u, 4 ^ N.of_nat (S P) <=? Yn) else None.
Lemma landW_ok c P r u hb : landW (AP P) c P r = Some (u, hb) -> LandW c P r u hb.
Proof.
  unfold landW. cbv zeta. fold (Y1 P r).
  set (Y := (Y1 P r + uD c)%Z). set (Yn := Z.to_N Y). set (w := lowW Yn P).
  set (k := (P - length (uvi c))%nat).
  match goal with |- context [if ?b then _ else _] => destruct b eqn:H end; [|discriminate].
  intro E. injection E as <- <-.
  apply andb_prop in H as [H H7]. apply andb_prop in H as [H H6]. apply andb_prop in H as [H H5].
  apply andb_prop in H as [H H4]. apply andb_prop in H as [H H3]. apply andb_prop in H as [H H2].
  apply andb_prop in H as [H0 H1].
  apply N.eqb_eq in H0. apply N.leb_le in H1. apply Z.leb_le in H2. apply N.eqb_eq in H3. apply N.ltb_lt in H4.
  apply pseq_ok in H5.
  apply (land_low c P r Yn (firstn k w) (map unfz (uvi c))); try assumption.
  - fold w. rewrite <- H5. symmetry. apply firstn_skipn.
  - apply length_map.
  - apply Tv_unfz.
  - unfold Yn. rewrite Z2N.id by exact H2. reflexivity.
  - exact (isS_okG _ H6).
  - exact (isS_okG _ H7).
Qed.
Definition crossRes : Type := (nat * list run * N * N * N * list run)%type.
Definition canonArrS (x : lscfg) : option (nat * N * N * N * list run * list run * list titem) :=
  match x with
  | ((c, Z), []) =>
    match mklmvS c with
    | Some v =>
      match vdec v, vR v with
      | Some (FO q t1, s), (S0, G) :: Rt =>
        if (tail_eqb (vT v) t1 && list_nat_eqb (vDg v) (fst (lin3e1b_fastphi2.phiFNW2 (FO q t1) s)))%bool
        then Some (q, s, vn v, G, vL0 v, Rt, Z) else None
      | _, _ => None
      end
    | None => None
    end
  | _ => None
  end.
Lemma canonArrS_den x q s n G L0 Rt Z : canonArrS x = Some (q, s, n, G, L0, Rt, Z) ->
  sdenL x = cfgR (den L0 0inf) (N.to_nat n) (enc (phiO q (N.to_nat s)))
                 (tc t1 *> [S0]^^(N.to_nat G) *> den Rt (den (matI Z) 0inf)).
Proof.
  unfold canonArrS. destruct x as [[c Z0] ZL]. destruct ZL as [|zl ZL]; [|discriminate].
  destruct (mklmvS c) as [v|] eqn:E; [|discriminate].
  destruct (mklmvS_spec _ _ E) as [E0 EX]. specialize (EX (matI Z0)).
  pose proof (mklmv_den _ _ EX) as [D _].
  destruct (mklmv_inv _ _ E0) as (LL & RR & n0 & L00 & Dg & T & R' & -> & E1 & E2 & E3 & ->).
  cbn [vapp mkv vdec vR vT vDg vn vL0 vX] in *.
  destruct (decodeW Dg T) as [[[P0 T0|P0 T0|P0|P0] s0]|]; try discriminate.
  destruct T0; try discriminate. destruct R' as [|[[] G0] R0]; try discriminate.
  destruct (tail_eqb T t1 && _)%bool eqn:Eb; [|discriminate].
  apply andb_prop in Eb as [ET ED]. apply tail_eqb_eq in ET. apply list_nat_eqb_eq in ED. subst T.
  intro H. injection H as <- <- <- <- <- <- <-.
  rewrite sdenL_nil. cbn [sden]. rewrite D, ED, phiW_O. cbn [app den]. rewrite den_app. reflexivity.
Qed.
Definition outCfg (P : nat) (L : list run) (s n G : N) (R : list run) (Z : list titem) : lscfg :=
  ((lm_out L n (enc (fst (lin3e1b_fastphi2.phiFNW2 (FO (S P) t1) s))) t1 ((S0, G) :: R), Z), []).
Lemma outCfg_den P L s n G R Z :
  sdenL (outCfg P L s n G R Z) =
  cfgR (den L 0inf) (N.to_nat n) (enc (phiO (S P) (N.to_nat s))) (tc t1 *> [S0]^^(N.to_nat G) *> den R (den (matI Z) 0inf)).
Proof.
  unfold outCfg. rewrite sdenL_nil. cbn [sden]. rewrite lm_out_app, lm_out_den, phiW_O. cbn [app den].
  rewrite den_app. reflexivity.
Qed.
