(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e51_to_e111_item.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e105_skel.
Import lin3b1_jump lin3e51_wakef lin3e93_sweep.
Definition rN (h : N) : nat := N.to_nat (h mod 4).
Definition skel : Type := (kd * nat * nat * nat)%type.
Definition bokP (bp b : nat) : Prop := (bp < 4 /\ b = bp) \/ (bp = 4 /\ (b = 0 \/ b = 2)) \/ (bp = 5 /\ (b = 1 \/ b = 3)).
Definition fits (s : sst) (K : skel) : Prop :=
  let '(k, Hd, q, Iv) := s in let '(k', hl, q', bp) := K in k = k' /\ length Hd = hl /\ q = q' /\ bokP bp (bres Iv).
Definition flipH (hl : nat) : nat := if Nat.eqb hl 1 then 0 else 1.
Definition kmk (K : skel) (rho : nat) : option skel :=
  let '(k, hl, q, bp) := K in
  match k with
  | KE => Some (KE, hl, S q, rho)
  | K1 => Some (K1, hl, S q, rho)
  | KV => match bp with
          | 0 => Some (KV, hl, S q, rho)
          | 1 => Some (K1, flipH hl, (if Nat.eqb hl 1 then q else q - 1), 4 + rho mod 2)
          | 2 | 3 => Some (KE, hl, q, rho)
          | _ => None
          end
  end.
Definition kend (K : skel) (o : bool) (gam : nat) : option skel :=
  let '(k, hl, q, bp) := K in
  match k with
  | KE => if (bp <? 3) || (bp =? 4) then Some (if o then (KV, hl, 3 + q, gam) else (K1, hl, 2 + q, gam)) else None
  | K1 => if (bp =? 0) || (bp =? 2) || (bp =? 4)
          then Some (if o then (KE, flipH hl, (if Nat.eqb hl 1 then 3 + q else 2 + q), gam) else (KV, hl, 3 + q, gam)) else None
  | KV => if o then match bp with 1 => Some (KE, hl, S q, gam) | 2 | 3 => Some (KV, hl, 2 + q, gam) | _ => None end
          else match bp with 2 | 3 => Some (K1, hl, S q, gam) | _ => None end
  end.
Definition kfrz (K : skel) : option skel :=
  let '(k, hl, q, bp) := K in
  match k with
  | KE => if (bp =? 1) || (bp =? 3) || (bp =? 5) then Some (KE, flipH hl, (if Nat.eqb hl 1 then S q else q), 0) else None
  | _ => None
  end.
Lemma bres_lt Iv : bres Iv < 4.
Proof. unfold bres. lia. Qed.
Lemma p4S' q : p4 (S q) = (4 * p4 q)%Z.
Proof. rewrite !p4_eq. replace (Z.of_nat (S q)) with (Z.succ (Z.of_nat q)) by lia. rewrite Z.pow_succ_r by lia. reflexivity. Qed.
Lemma par_aux (Iv P : Z) (h : N) : bres Iv = 1 -> (P mod 4 = 0)%Z ->
  bokP (4 + rN h mod 2) (bres ((- Iv + 3 + P) / 2 - Z.of_N h)).
Proof.
  unfold bres, rN. intros H1 H2.
  assert (exists d, (- Iv = 4 * d + 1)%Z) as [d Ed] by (exists ((- Iv) / 4)%Z; lia).
  assert (exists e, (P = 4 * e)%Z) as [e Ee] by (exists (P / 4)%Z; lia).
  replace ((- Iv + 3 + P) / 2)%Z with (2 * d + 2 + 2 * e)%Z by (rewrite Ed, Ee; lia).
  assert (exists a r, (Z.of_N h = 4 * a + r /\ 0 <= r < 4)%Z /\ N.to_nat (h mod 4) = Z.to_nat r) as (a & r & [Ea Hr] & Er).
  { exists (Z.of_N h / 4)%Z, (Z.of_N h mod 4)%Z. split; (clear; lia). }
  rewrite Er, Ea.
  assert (r = 0 \/ r = 1 \/ r = 2 \/ r = 3)%Z as R by (clear - Hr; lia).
  destruct (Z.Even_or_Odd (2 * a - d - 1 - e)) as [[k Ek]|[k Ek]];
  match goal with |- bokP _ (Z.to_nat (?X mod 4)) => first [ replace X with (r + k * 4)%Z by (clear - Ek; (first [clear - Ek; lia | clear; lia | lia])) | replace X with (2 + r + k * 4)%Z by (clear - Ek; lia) ] end;
  rewrite Z_mod_plus_full; destruct R as [ -> | [ -> | [ -> | -> ] ] ]; vm_compute; (clear - Hr; lia).
Qed.
Lemma m4 (x : Z) : ((4 * x) mod 4 = 0)%Z.
Proof. rewrite Z.mul_comm. apply Z_mod_mult. Qed.
Ltac ifs H := repeat match type of H with
  | (if ?c then _ else _) = Some _ => let C := fresh "C" in destruct c eqn:C; [|try discriminate H]
  end.
Ltac fin HV HK := apply Some_inj in HV; subst; cbn [kmk kend kfrz Nat.eqb Nat.ltb Nat.leb orb] in HK; apply Some_inj in HK; subst;
  unfold fits, bokP, flipH, rN in *; cbn [length Nat.eqb] in *; repeat split; try reflexivity; try lia.
Theorem vmk_sk s h s' K K' : vmk s h = Some s' -> fits s K -> kmk K (rN h) = Some K' -> fits s' K'.
Proof.
  destruct s as [[[k Hd] q] Iv], K as [[[k0 hl] q0] bp]. intros HV (<- & <- & <- & HB) HK. unfold vmk in HV.
  pose proof (bres_lt Iv) as BL. pose proof (p4S' q) as PS.
  destruct k.
  - destruct (bres Iv) as [|[|[|[|b]]]] eqn:EB; [| | | |(clear - BL; lia)]; ifs HV; fin HV HK; unfold bres in *; (clear; (clear; lia)).
  - destruct (bres Iv) as [|[|[|[|b]]]] eqn:EB; [| | | |(clear - BL; lia)]; ifs HV; fin HV HK; unfold bres in *; (clear; lia).
  - cbn [kmk] in HK. unfold bokP in HB.
    destruct (bres Iv) as [|[|[|[|b]]]] eqn:EB; [| | | |(clear - BL; lia)];
      (destruct bp as [|[|[|[|[|[|bp]]]]]]; try discriminate HK; try (exfalso; (first [clear - BL HB; lia | clear; lia | clear - HB; lia | lia]))).
    + ifs HV. fin HV HK. unfold bres in *; lia.
    + destruct Hd as [|hd [|hd2 Hd]]; cbv zeta in HV; ifs HV; bools; apply Some_inj in HV; subst s'; apply Some_inj in HK; subst K';
        unfold fits, flipH; cbn [length Nat.eqb]; (split; [reflexivity|]); (split; [reflexivity|]); (split; [reflexivity|]);
        first [ rewrite PS; apply (par_aux Iv (4 * p4 q) h EB (m4 _))
              | destruct q as [|q']; [(clear - H;lia)|]; rewrite (p4S' q'); replace (2 * (4 * p4 q'))%Z with (4 * (2 * p4 q'))%Z by (clear - BL;lia);
                apply (par_aux Iv _ h EB (m4 _)) ].
    + ifs HV. fin HV HK. unfold bres in *; lia.
    + ifs HV. fin HV HK. unfold bres in *; lia.
Qed.
Theorem vend_sk s o g s' K K' : vend s o g = Some s' -> fits s K -> kend K o (rN g) = Some K' -> fits s' K'.
Proof.
  destruct s as [[[k Hd] q] Iv], K as [[[k0 hl] q0] bp]. intros HV (<- & <- & <- & HB) HK. unfold vend in HV. cbv zeta in HV.
  pose proof (bres_lt Iv) as BL. unfold bokP in HB. cbn [kend] in HK.
  destruct k; (destruct (bres Iv) as [|[|[|[|b]]]] eqn:EB; [| | | |(clear - BL; lia)]);
    (destruct bp as [|[|[|[|[|[|bp]]]]]]; try (exfalso; (first [clear - HB; (first [clear - HB; lia | clear; lia | lia]) | clear; (clear; lia) | (clear; lia)])));
    cbn [Nat.eqb Nat.ltb Nat.leb orb andb Nat.even] in HK, HV; destruct o; try discriminate HK; try discriminate HV;
    try (destruct Hd as [|hd [|hd2 Hd]]); cbv zeta in HV; ifs HV; fin HV HK; unfold bres in *;
    rewrite ?(p4S' q) in *; generalize dependent (p4 q); intros; (clear; (clear; lia)).
Qed.
Lemma LpN_m4 p : (LpN p mod 4 = 1)%N.
Proof. destruct p as [|p]; [reflexivity|]. cbn [LpN]. lia. Qed.
Theorem vfrz_sk s p g2 s' K K' : vfrz s p g2 = Some s' -> fits s K -> kfrz K = Some K' -> fits s' K'.
Proof.
  destruct s as [[[k Hd] q] Iv], K as [[[k0 hl] q0] bp]. intros HV (<- & <- & <- & HB) HK. unfold vfrz in HV. cbv zeta in HV.
  pose proof (bres_lt Iv) as BL. unfold bokP in HB. cbn [kfrz] in HK. pose proof (LpN_m4 p) as LM.
  destruct k; try discriminate HV.
  destruct (bchk p g2); cbn [andb] in HV; [|discriminate HV].
  destruct (bres Iv) as [|[|[|[|b]]]] eqn:EB; [| | | |(clear - BL; lia)]; cbn [Nat.odd Nat.even negb] in HV; try discriminate HV;
    (destruct bp as [|[|[|[|[|[|bp]]]]]]; try (exfalso; (first [clear - BL HB; (first [clear - HB; lia | clear; lia | lia]) | clear - HB; (clear; lia) | clear; (clear; lia) | (clear; lia)])));
    cbn [Nat.eqb orb] in HK; try discriminate HK;
    destruct Hd as [|hd [|hd2 Hd]]; cbv zeta in HV; ifs HV; fin HV HK; unfold bres in *;
    generalize dependent (p4 q); generalize dependent (LpN p); intros; (clear - EB LM; lia).
Qed.
End lin3e105_skel.

Module lin3e107_skel.
Import lin3b1_jump lin3e51_wakef lin3e51_vbf lin3e93_sweep lin3e105_skel lin3e107_sweep.
Definition kfrzX (K : skel) : option skel :=
  let '(k, hl, q, bp) := K in
  match k with
  | KE => kfrz (k, hl, q, bp)
  | K1 => if bp =? 3 then Some (K1, flipH hl, (if Nat.eqb hl 1 then S q else q), 0) else None
  | KV => if bp =? 1 then Some (KE, flipH hl, (if Nat.eqb hl 1 then q else q - 1), 5) else None
  end.
Lemma p4_m4 q : 1 <= q -> exists e, p4 q = (4 * e)%Z.
Proof. intro H. destruct q as [|q]; [lia|]. exists (p4 q). apply p4S'. Qed.
Theorem vfrzX_sk s p g2 s' K K' : vfrzX s p g2 = Some s' -> fits s K -> kfrzX K = Some K' -> fits s' K'.
Proof.
  destruct s as [[[k Hd] q] Iv], K as [[[k0 hl] q0] bp]. intros HV HF HK.
  destruct k.
  - destruct HF as (<- & HF). exact (vfrz_sk _ p g2 s' (KE, hl, q0, bp) K' HV (conj eq_refl HF) HK).
  - destruct HF as (<- & <- & <- & HB). unfold vfrzX in HV. cbv zeta in HV. cbn [kfrzX] in HK.
    pose proof (LpN_m4 p) as LM.
    destruct (bchk p g2 && Nat.eqb (bres Iv) 3)%bool eqn:C0; [|discriminate]. apply andb_true_iff in C0 as [_ CO]. apply Nat.eqb_eq in CO.
    destruct (bp =? 3) eqn:EB; [|discriminate]. apply Some_inj in HK. subst K'.
    destruct Hd as [|hd [|hd2 Hd]]; cbv zeta in HV; ifs HV; apply Some_inj in HV; subst s'; unfold fits, bokP, flipH; cbn [length Nat.eqb];
      (split; [reflexivity|]); (split; [reflexivity|]); (split; [reflexivity|]); left; (split; [(clear;lia)|]);
      unfold bres in *; generalize dependent (p4 q); generalize dependent (LpN p); intros; (clear - CO LM;lia).
  - destruct HF as (<- & <- & <- & HB). unfold vfrzX in HV. cbv zeta in HV. cbn [kfrzX] in HK.
    pose proof (LpN_m4 (p - 1)) as LM.
    destruct (bchkV p g2 && Nat.eqb (bres Iv) 1)%bool eqn:C0; [|discriminate]. apply andb_true_iff in C0 as [_ CO]. apply Nat.eqb_eq in CO.
    destruct (bp =? 1) eqn:EB; [|discriminate]. apply Some_inj in HK. subst K'.
    destruct Hd as [|hd [|hd2 Hd]]; cbv zeta in HV; ifs HV; bools;
      (assert (HQ : 1 <= q) by lia); destruct (p4_m4 q HQ) as [e Ee];
      apply Some_inj in HV; subst s'; unfold fits, bokP, flipH; cbn [length Nat.eqb];
      (split; [reflexivity|]); (split; [reflexivity|]); (split; [reflexivity|]); right; right; (split; [reflexivity|]);
      unfold bres in *; rewrite Ee; generalize dependent (LpN (p - 1)); intros; (clear - CO Ee LM;lia).
Qed.
End lin3e107_skel.
