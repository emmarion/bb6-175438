From BusyCoq Require BB62 TM.
From L3 Require lin3c1_cfdesc lin3e1b_fastphi2 lin3e47_fast lin3s6_kd lin3s9_uo.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_fast lin3e9_unit lin3s10_lm lin3s11_tape lin3s14_ltape lin3s17_cross lin3s17_fast lin3s17_place lin3s18_place.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Definition canonArrSW (x : lscfg) : option (nat * N * N * N * list run * list run * list titem) :=
  match x with
  | ((c, Z), []) =>
    match lin3e47_fast.mklmvSW c with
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
Lemma canonArrSW_eq x : canonArrSW x = canonArrS x.
Proof. destruct x as [[c Z] ZL]. unfold canonArrSW, canonArrS. rewrite lin3e47_fast.mklmvSW_eq. reflexivity. Qed.
Definition cellsFNW (Fm : fam) (s : N) : nat :=
  (rl (enc (fst (lin3e1b_fastphi2.phiFNW2 Fm s))) + tlen (snd (lin3e1b_fastphi2.phiFNW2 Fm s)))%nat.
Lemma cellsFNW_eq Fm s : cellsFNW Fm s = cellsFN Fm s.
Proof. unfold cellsFNW, cellsFN. rewrite lin3e1b_fastphi2.phiFNW2_eq. reflexivity. Qed.
Definition bOfW (q : nat) (s : N) : N :=
  (3 * s + N.of_nat (cellsFNW (FO q t1) (s - s)) - N.of_nat (cellsFNW (FO q t1) s) + N.of_nat (lin3c1_cfdesc.usedEndF4 q t1) + N.of_nat (cQ q))%N.
Lemma bOfW_eq q s : bOfW q s = bOfF q s.
Proof. rewrite bOfF_eq. unfold bOfW, bOf, usedFN. rewrite !cellsFNW_eq, lin3c1_cfdesc.usedEndF4_eq. reflexivity. Qed.
Definition placeBW (P : nat) (s G : N) : option N :=
  if ((s <=? 2 * LpN (S P)) && (bOfW (S P) s <=? G))%N then
    let y := (Z.of_N (G - bOfW (S P) s) - lin3s9_uo.UoQ P - lin3s6_kd.KdC P)%Z in
    if (0 <=? y)%Z then Some (Z.to_N y) else None
  else None.
Lemma placeBW_eq P s G : placeBW P s G = placeBf P s G.
Proof. unfold placeBW, placeBf. rewrite bOfW_eq. reflexivity. Qed.
Definition placeMoveSW (x : lscfg) : option (lscfg * nat) :=
  match canonArrSW x with
  | Some (S P, s, n, G, L0, Rt, Z) =>
    if ((1 <=? P) && (placeMin <=? P))%nat%bool then
      match placeBW P s G with
      | Some g => Some (placeOutS P s n g L0 Rt Z, P)
      | None => None
      end
    else None
  | _ => None
  end.
Lemma placeMoveSW_eq x : placeMoveSW x = placeMoveS x.
Proof.
  unfold placeMoveSW, placeMoveS, placeMoveSP. rewrite canonArrSW_eq.
  destruct (canonArrS x) as [[[[[[[q s] n] G] L0] Rt] Z]|]; [|reflexivity]. destruct q as [|P]; [reflexivity|].
  rewrite placeBW_eq. reflexivity.
Qed.
Theorem placeMoveSW_sound x y k : placeMoveSW x = Some (y, k) -> sdenL x -[tm]->* sdenL y.
Proof. rewrite placeMoveSW_eq. apply placeMoveS_sound. Qed.
