From BusyCoq Require BB62 TM.
From L3 Require lin3e0_fastphi lin3s11_train.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3k_phi lin3b1_jump lin3b2_rle lin3s3_ret lin3s7_blk lin3e15_ucls lin3e15_cross lin3e15_inst lin3s14_ltape lin3s17_cross lin3s17_fast.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Fixpoint lowN (l : list N) (h : nat) : list ps := match h with O => [] | S h' => pairOf (nth h' l 0) :: lowN l h' end.
Fixpoint lowL (l : list N) (h : nat) (acc : list ps) {struct h} : list ps :=
  match h with
  | O => acc
  | S h' => match l with [] => lowL [] h' (pD :: acc) | d :: l' => lowL l' h' (pairOf d :: acc) end
  end.
Definition lowWL (T : N) (h : nat) : list ps := lowL (tl (lin3e0_fastphi.digN T)) h [].
Lemma lowN_nil h : lowN [] h = repeat pD h.
Proof. induction h as [|h IH]; [reflexivity|]. cbn [lowN repeat]. rewrite IH. destruct h; reflexivity. Qed.
Lemma repeat_snoc {A} (a : A) h : repeat a h ++ [a] = a :: repeat a h.
Proof. induction h as [|h IH]; [reflexivity|]. cbn [repeat app]. rewrite IH. reflexivity. Qed.
Lemma lowN_cons d l h : lowN (d :: l) (S h) = lowN l h ++ [pairOf d].
Proof. induction h as [|h IH]; [reflexivity|]. change (lowN (d :: l) (S (S h))) with (pairOf (nth h l 0) :: lowN (d :: l) (S h)). rewrite IH. reflexivity. Qed.
Lemma lowL_spec h : forall l acc, lowL l h acc = lowN l h ++ acc.
Proof.
  induction h as [|h IH]; intros l acc; [reflexivity|]. destruct l as [|d l]; cbn [lowL].
  - rewrite IH, !lowN_nil. change (repeat pD (S h)) with (pD :: repeat pD h). rewrite <- repeat_snoc, <- app_assoc. reflexivity.
  - rewrite IH, lowN_cons, <- app_assoc. reflexivity.
Qed.
Lemma lowW_lowN T h : lowW T h = lowN (tl (lin3e0_fastphi.digN T)) h.
Proof.
  destruct (lin3e0_fastphi.digN_spec T) as [Hv HF].
  induction h as [|h IH]; [reflexivity|]. cbn [lowW lowN]. rewrite IH. f_equal. f_equal.
  rewrite <- Hv at 1. rewrite lin3s11_train.val4_digit by exact HF.
  destruct (lin3e0_fastphi.digN T); destruct h; reflexivity.
Qed.
Lemma lowWL_eq T h : lowWL T h = lowW T h.
Proof. unfold lowWL. rewrite lowL_spec, app_nil_r, lowW_lowN. reflexivity. Qed.
Definition landWL (A : Z) (c : ucl) (P : nat) (r : N) : option (list ps * bool) :=
  let Y := (A - 4 * Z.of_N (r / 4) + uD c)%Z in let Yn := Z.to_N Y in
  if (r mod 4 =? ub c) && (RloG c P <=? r) && (0 <=? Y)%Z && (Yn mod 4 =? 0) && (Yn <? 2 * 4 ^ N.of_nat (S P)) then
    let w := lowWL Yn P in
    let k := (P - length (uvi c))%nat in let u := firstn k w in
    if pseq (skipn k w) (map unfz (uvi c)) && isS (okGc (u ++ uvi c)) && isS (okGc (u ++ uvo c))
    then Some (u, 4 ^ N.of_nat (S P) <=? Yn) else None
  else None.
Lemma landWL_eq d A c P r : landWL A c P r = landWf d A c P r.
Proof. unfold landWL, landWf. cbv zeta. rewrite lowWL_eq, lowF_eq. reflexivity. Qed.
Fixpoint firstLandL (A : Z) (cs : list ucl) (P : nat) (r : N) : option (ucl * list ps * bool) :=
  match cs with
  | [] => None
  | c :: cs' => match landWL A c P r with Some (u, hb) => Some (c, u, hb) | None => firstLandL A cs' P r end
  end.
Lemma firstLandL_eq d A P r : forall cs, firstLandL A cs P r = firstLandf d A cs P r.
Proof. induction cs as [|c cs IH]; [reflexivity|]. cbn [firstLandL firstLandf]. rewrite (landWL_eq d), IH. reflexivity. Qed.
Fixpoint crossRL (cs : list ucl) (A K : Z) (P : nat) (R L : list run) (s n G r : N) {struct R} : crossRes :=
  match R with
  | (S1, m) :: (S0, G2) :: R' =>
    if (m =? 6) && (4096 <=? G2) then
      match firstLandL A cs P r with
      | Some (c, u, hb) =>
        let Yh := YhOf A P r hb in let cu := cellsW u in
        let s1 := exSf c P Yh cu hb in let n1 := exNf c P Yh cu hb in
        let L1 := stackN [2; 6 + 3 * s + n] ++ L in
        let rn := (Z.of_N G2 - 4 + 4 * Z.of_N r - K)%Z in
        if (0 <=? rn)%Z then
          let '(k, L', s', n', G', R'') := crossRL cs A K P R' L1 s1 n1 (G2 - ue c) (Z.to_N rn) in
          (S k, L', s', n', G', R'')
        else (1%nat, L1, s1, n1, G2 - ue c, R')
      | None => (O, L, s, n, G, R)
      end
    else (O, L, s, n, G, R)
  | _ => (O, L, s, n, G, R)
  end.
Lemma crossRL_eq cs d A K P : forall R L s n G r, crossRL cs A K P R L s n G r = crossRf cs d A K P R L s n G r.
Proof.
  fix IH 1. intros R L s n G r.
  destruct R as [|[[|] m] [|[[|] G2] R']]; try reflexivity.
  change (crossRL cs A K P ((S1, m) :: (S0, G2) :: R') L s n G r) with
    (if (m =? 6) && (4096 <=? G2) then
      match firstLandL A cs P r with
      | Some (c, u, hb) =>
        let Yh := YhOf A P r hb in let cu := cellsW u in
        let s1 := exSf c P Yh cu hb in let n1 := exNf c P Yh cu hb in
        let L1 := stackN [2; 6 + 3 * s + n] ++ L in
        let rn := (Z.of_N G2 - 4 + 4 * Z.of_N r - K)%Z in
        if (0 <=? rn)%Z then
          let '(k, L', s', n', G', R'') := crossRL cs A K P R' L1 s1 n1 (G2 - ue c) (Z.to_N rn) in
          (S k, L', s', n', G', R'')
        else (1%nat, L1, s1, n1, G2 - ue c, R')
      | None => (O, L, s, n, G, (S1, m) :: (S0, G2) :: R')
      end
    else (O, L, s, n, G, (S1, m) :: (S0, G2) :: R')).
  change (crossRf cs d A K P ((S1, m) :: (S0, G2) :: R') L s n G r) with
    (if (m =? 6) && (4096 <=? G2) then
      match firstLandf d A cs P r with
      | Some (c, u, hb) =>
        let Yh := YhOf A P r hb in let cu := cellsW u in
        let s1 := exSf c P Yh cu hb in let n1 := exNf c P Yh cu hb in
        let L1 := stackN [2; 6 + 3 * s + n] ++ L in
        let rn := (Z.of_N G2 - 4 + 4 * Z.of_N r - K)%Z in
        if (0 <=? rn)%Z then
          let '(k, L', s', n', G', R'') := crossRf cs d A K P R' L1 s1 n1 (G2 - ue c) (Z.to_N rn) in
          (S k, L', s', n', G', R'')
        else (1%nat, L1, s1, n1, G2 - ue c, R')
      | None => (O, L, s, n, G, (S1, m) :: (S0, G2) :: R')
      end
    else (O, L, s, n, G, (S1, m) :: (S0, G2) :: R')).
  rewrite (firstLandL_eq d).
  destruct ((m =? 6) && (4096 <=? G2)); [|reflexivity].
  destruct (firstLandf d A cs P r) as [[[c u] hb]|]; [|reflexivity].
  cbv zeta. destruct (0 <=? Z.of_N G2 - 4 + 4 * Z.of_N r - K)%Z; [|reflexivity].
  rewrite IH. reflexivity.
Qed.
Definition crossMoveL (x : lscfg) : option (lscfg * nat) :=
  match canonArrS x with
  | Some (S P, s, n, G, L0, Rt, Z) =>
    if ((1 <=? P)%nat && hasMarker Rt && (s <=? 2 * LpN (S P)))%bool then
      let b := bOfF (S P) s in
      if b <=? G then
        let '(k, L', s', n', G', R'') := crossRL allcls (APf P) (KUf P) P Rt L0 s n G (G - b) in
        match k with O => None | S _ => Some (outCfg P L' s' n' G' R'' Z, k) end
      else None
    else None
  | _ => None
  end.
Lemma crossMoveL_eq x : crossMoveL x = crossMoveF x.
Proof.
  unfold crossMoveL, crossMoveF. destruct (canonArrS x) as [[[[[[[q s] n] G] L0] Rt] Z]|]; [|reflexivity].
  destruct q as [|P]; [reflexivity|]. destruct (_ && _ && _)%bool; [|reflexivity]. cbv zeta.
  destruct (bOfF (S P) s <=? G); [|reflexivity]. rewrite (crossRL_eq allcls 20). reflexivity.
Qed.
Theorem crossMoveL_sound x y k : crossMoveL x = Some (y, k) -> sdenL x -[tm]->* sdenL y.
Proof. rewrite crossMoveL_eq. apply crossMoveF_sound. Qed.
