From Coq Require Import Lia. Unset Lia Cache. Unset Nia Cache.
(* lin3z09: AEND (609) with a linear-time word value, and WIN (426) with a lazy split search, for L3 = 1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC.
   beY / rvalY / rhoTY = lin3s12_aend.BEc / rvalF / rhoTF (base-4 digits written as constructors: BEc multiplies the growing number every 16 letters);
   try_aendY = lin3s13_reent.try_aend4_vF13;  wtryY = lin3r4_win.wtry (whose let evaluates all 24 splits under vm_compute);  try_winY = try_win_v. *)
From BusyCoq Require Import Individual62.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3e0_sim7 lin3s4_sim lin3s10_lm.
From L3 Require Import lin3d32_rho lin3d32_climb lin3d32_dd lin3s12_aend lin3s13_reent.
From L3 Require Import lin3z09_reg.
From L3 Require lin3s4_aend lin3m2_rcfg lin3s9_uo lin3r4_win lin3r3_macro lin3r3_junc.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.

Fixpoint beY (u : list ps) (v : N) : N :=
  match u with [] => v | x :: u' => beY u' (match x with lin3k_phi.pA => dc3 v | pB => dc2 v | pC => dc1 v | _ => dc0 v end) end.
Lemma beY_ok u : forall v, Z.of_N (beY u v) = Z.of_N v * 4 ^ Z.of_nat (length u) + BE u.
Proof.
  induction u as [|x u IH]; intro v; [cbn; lia|]. cbn [beY BE length]. rewrite IH. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
  destruct (dc_ok v) as (E0 & E1 & E2 & E3).
  destruct x; cbn [cX]; rewrite ?E0, ?E1, ?E2, ?E3, ?N2Z.inj_add, ?N2Z.inj_mul; ring.
Qed.
Definition rvalY (w : list ps) : Z :=
  let '(u, r) := splitR w in
  Z.of_N (dv3 (Z.to_N (Z.of_N (rp0 (S (length r)) (beY u 0)) - Cs u))) + Es u + r0 r.
Lemma rp0_pow n : forall v, Z.of_N (rp0 n v) = Z.of_N v * 4 ^ Z.of_nat n.
Proof.
  induction n as [|n IH]; intro v; [cbn; lia|]. cbn [rp0]. rewrite IH. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
  destruct (dc_ok v) as (E0 & _). rewrite E0, N2Z.inj_mul. ring.
Qed.
Lemma rvalY_eq w : rvalY w = rvalF w.
Proof.
  unfold rvalY, rvalF. destruct (splitR w) as [u r]. rewrite dv3_eq, rp0_pow, beY_ok, BEc_eq. do 5 f_equal.
  rewrite Nat2Z.inj_succ. unfold Z.succ. cbn [Z.of_N]. ring.
Qed.
Definition rhoTY (w : list ps) : option (Z * Z) := if validF w then Some (rvalY w, Z.of_N (LpN (length w))) else None.
Lemma rhoTY_eq w : rhoTY w = rhoTF w.
Proof. unfold rhoTY, rhoTF. rewrite rvalY_eq. reflexivity. Qed.
Fixpoint firstOKY (P : nat) (f : Z) (cs : list (nat * list ps)) : option (nat * list ps) :=
  match cs with
  | [] => None
  | (h, w) :: cs' =>
      match rhoTY w with
      | None => firstOKY P f cs'
      | Some (r, l) =>
          let g := (UdF P h w r l + f)%Z in
          if (Nat.eqb (length w) P) && (Nat.leb h 1) && negb (hasBp w) && ((g =? 0)%Z || (g =? 2)%Z) then
            match outWG h w (Z.to_nat g) with Some o => Some o | None => firstOKY P f cs' end
          else firstOKY P f cs'
      end
  end.
Lemma firstOKY_eq P f cs : firstOKY P f cs = firstOKG P f cs.
Proof. induction cs as [|[h w] cs IH]; [reflexivity|]. cbn [firstOKY firstOKG]. rewrite rhoTY_eq, IH. reflexivity. Qed.
Definition firstOKLY (P : nat) (f : Z) : option (nat * list ps) :=
  match firstOKY P f (candF1 P f) with Some o => Some o | None => firstOKY P f (candF2 P f) end.
Fixpoint climbY (P : nat) (f : Z) (Hz : list Z) (o : nat * list ps) : option (nat * Z * (nat * list ps)) :=
  match Hz with
  | [] => Some (P, f, o)
  | H :: Hz' =>
      if andb (andb (Z.leb f 2) (Z.even f)) (Z.leb 4 H) then
        match firstOKLY P f with None => None | Some o' => climbY (S P) (4 * f + H - 4)%Z Hz' o' end
      else None
  end.
Lemma climbY_eq Hz : forall P f o, climbY P f Hz o = climbChkG P f Hz o.
Proof.
  induction Hz as [|H Hz IH]; intros P f o; [reflexivity|]. cbn [climbY climbChkG]. destruct (andb _ _); [|reflexivity].
  unfold firstOKLY, firstOKL. rewrite !firstOKY_eq. destruct (match firstOKG P f (candF1 P f) with Some o => Some o | None => _ end); [apply IH|reflexivity].
Qed.
Definition aendChkY (P : nat) (f : Z) (q k : nat) : option (list ps * Z * nat) :=
  match climbY P f (hcZ q) (0%nat, []) with
  | Some (Pt, ft, (h, w)) => if andb (Z.leb ft 2) (Z.eqb (ft mod 4) 2) then ddChk Pt ft h w k else None
  | None => None
  end.
Lemma aendChkY_eq P f q k : aendChkY P f q k = aendChkG P f q k.
Proof. unfold aendChkY, aendChkG. rewrite climbY_eq. reflexivity. Qed.
Local Close Scope Z_scope.
Definition try_aendY (v : lmv) (c : rcfg) : option (rcfg * N) :=
  if N.eqb (vn v) 2 then
    let P := vP v in
    if (vmem v && tail_eqb (vT v) t1)%bool then
    match vR v with
    | (S0, G) :: Rt =>
      let q0 := (lin3m2_rcfg.nmk Rt - 1)%nat in
      match lin3s4_aend.hcm q0 Rt with
      | Some ((S0, Gd) :: Rr) =>
        match aendChkY P ((Z.of_N G - lin3s9_uo.UoQ P) + c1F13 P)%Z q0 2 with
        | Some (wb, _, u) =>
          if (N.of_nat (4 + u) <=? Gd)%N then
            let XB := (2 :: dg wb ++ [0])%nat in
            Some (outY (vL0 v) (lin3m2_rcfg.nBN (vDg v) XB G q0 u) XB tE (pushn S0 (Gd - N.of_nat (4 + u)) Rr), 0%N)
          else None
        | None => None
        end
      | _ => None
      end
    | _ => None
    end
    else None
  else None.
Lemma try_aendY_eq v c : try_aendY v c = try_aend4_vF13 v c.
Proof.
  unfold try_aendY, try_aend4_vF13. destruct (N.eqb (vn v) 2); [|reflexivity]. cbv zeta. destruct (_ && _)%bool; [|reflexivity].
  destruct (vR v) as [|[[] G] Rt]; try reflexivity. destruct (lin3s4_aend.hcm _ Rt) as [[|[[] Gd] Rr]|]; try reflexivity.
  rewrite aendChkY_eq. destruct (aendChkG _ _ _ _) as [[[wb z] u]|]; [|reflexivity]. rewrite outY_eq. reflexivity.
Qed.

(* ---------- WIN ---------- *)
Fixpoint wtryY (cnt : nat) (Ds : list nat) (lD : nat) (L : nat) (T : tailT) (W : list Sym)
  : option (list nat * list nat * (nat * list nat * tailT * nat * N)) :=
  match cnt with
  | O => None
  | S c =>
    let a := lD - L in
    let U := firstn a Ds in
    if forallb (fun x => x <=? 1) U then
      let Ld := skipn a Ds in
      match lin3r4_win.wres Ld T W with
      | Some x => Some (U, Ld, x)
      | None => if L <? lD then wtryY c Ds lD (L + 2) T W else None
      end
    else if L <? lD then wtryY c Ds lD (L + 2) T W else None
  end.
Lemma wtryY_eq cnt : forall Ds L T W, wtryY cnt Ds (length Ds) L T W = lin3r4_win.wtry cnt Ds L T W.
Proof.
  induction cnt as [|c IH]; intros Ds L T W; [reflexivity|]. cbn [wtryY lin3r4_win.wtry]. rewrite IH. reflexivity.
Qed.
Definition try_winY (v : lmv) (c : rcfg) : option (rcfg * N) :=
  match vDg v with
  | 2 :: Ds =>
    match lin3r4_win.wordW lin3r4_win.WRUNS (vR v) with
    | Some W =>
      if match W with [] => match decodeY (vDg v) (vT v) with None => true | Some _ => false end | _ => true end then
      match strip W (vR v) with
      | Some R'' =>
        match wtryY lin3r3_macro.JTRIES Ds (length Ds) 7 (vT v) (lin3r3_macro.rcells W) with
        | Some (U, _, (K, Ld', T', z, k)) =>
          match rest_take R'' (N.of_nat (K * lin3r3_junc.ZR)) with
          | Some R3 => Some (outY (vL0 v) (vn v + N.of_nat (3 * K)) (2 :: U ++ Ld') T' (pushn S0 (N.of_nat z) R3), k)
          | None => None
          end
        | None => None
        end
      | None => None
      end
      else None
    | None => None
    end
  | _ => None
  end%nat.
Lemma try_winY_eq v c : try_winY v c = try_win_v v c.
Proof.
  unfold try_winY, try_win_v. destruct (vDg v) as [|[|[|[|d]]] Ds]; try reflexivity.
  destruct (lin3r4_win.wordW _ _) as [W|]; [|reflexivity]. unfold lin3r4_win.wguard. rewrite decodeY_eq.
  match goal with |- (if ?b then _ else _) = _ => destruct b end; [|reflexivity].
  destruct (strip W (vR v)) as [R2|]; [|reflexivity]. rewrite wtryY_eq.
  destruct (lin3r4_win.wtry _ _ _ _ _) as [[[U Ld] [[[[K Ld'] T'] z] k]]|]; [|reflexivity].
  destruct (rest_take _ _) as [R3|]; [|reflexivity]. rewrite outY_eq. reflexivity.
Qed.
