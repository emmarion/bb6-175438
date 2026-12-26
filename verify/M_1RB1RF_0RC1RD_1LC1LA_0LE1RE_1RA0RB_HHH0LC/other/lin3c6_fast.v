From L3 Require lin3c4_cchild lin3e0_fastphi lin3e1b_sim8 lin3e1b_sim9 lin3m3_ovf lin3s15_lift lin3s5_child lin3s5_resume lin3s9_child.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3b2_rle lin3b2_sim lin3s11_frame lin3s14_ltape lin3s14_lmove lin3s10_lm lin3s14_rmac2 lin3s14_fb lin3t_round lin3k_phi lin3b2_fast lin3s22_once lin3e47_chain lin3e47_frame.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e47_fast.
Fixpoint refine8H (fuel : nat) (Fm : fam) (s g k : N) (cs : nat) : option (N * (list nat * tailT) * N) :=
  match fuel with
  | O => None
  | S f => if (k =? 0)%N then None else
           let PS := phiFNH Fm (s - k) in
           let u := (3 * k + N.of_nat (cellsP PS) - N.of_nat cs)%N in
           if (u <=? g)%N then Some (k, PS, u) else refine8H f Fm s g (k - ((u - g) / 3 + 1)) cs
  end.
Lemma refine8H_eq fuel : forall Fm s g k cs, refine8H fuel Fm s g k cs = lin3e1b_sim8.refine8 fuel Fm s g k cs.
Proof.
  induction fuel as [|f IH]; intros Fm s g k cs; [exact eq_refl|]. cbn [refine8H lin3e1b_sim8.refine8].
  destruct (k =? 0)%N; [exact eq_refl|]. rewrite phiFNH_eq. cbv zeta.
  match goal with |- (if ?b then _ else _) = _ => destruct b end; [exact eq_refl|apply IH].
Qed.
Definition choose8H (Fm : fam) (s : N) (cs : nat) (R' : list run) : option (N * (list nat * tailT) * N) :=
  match avail R' with
  | None => let PS := phiFNH Fm 0 in Some (s, PS, (3 * s + N.of_nat (cellsP PS) - N.of_nat cs)%N)
  | Some g => refine8H 6 Fm s g (N.min s (g / 3)) cs
  end.
Lemma choose8H_eq Fm s cs R' : choose8H Fm s cs R' = lin3e1b_sim8.choose8 Fm s cs R'.
Proof.
  unfold choose8H, lin3e1b_sim8.choose8. destruct (avail R'); [exact (refine8H_eq 6 _ _ _ _ _)|rewrite phiFNH_eq; exact eq_refl].
Qed.
Definition try_jump9H (v : lmv) : option (rcfg * N) :=
  if room_ok (vR v) then
  match vdec v with
  | Some (Fm, s) =>
    if (0 <? s)%N then if famOKb Fm then if (s <=? lin3e0_fastphi.maxSNW Fm)%N then
      let PS := phiv (vphi v) Fm s in
      if list_nat_eqb (vDg v) (fst PS) then if tail_eqb (vT v) (snd PS) then
        match choose8H Fm s (cellsP PS) (vR v) with
        | Some (k, PSk, u) =>
          if (k <=? s)%N then
            match rest_take (vR v) u with
            | Some R2 => Some (lm_out (vL0 v) (vn v + 3 * k) (enc (fst PSk)) (snd PSk) R2, lin3e1b_sim9.jcount9 Fm k)
            | None => None
            end
          else None
        | None => None
        end
      else None else None else None else None else None
  | None => None
  end
  else None.
Lemma try_jump9H_eq v : try_jump9H v = try_jump9W v.
Proof. unfold try_jump9H, try_jump9W. cbv zeta. dmw ltac:(rewrite ?choose8H_eq). Qed.
Definition at_lm9H (v : lmv) (c : rcfg) : option (rcfg * N) :=
  match try_jump9H v with
  | Some r => Some r
  | None => match try_round (vn v) (vL0 v) (vX v) (vT v) (vR v) with
            | Some r => Some r
            | None => lin3e1b_sim8.try_sweep (vn v) (vL0 v) (vX v) (vT v) (vR v)
            end
  end.
Lemma at_lm9H_eq v c : at_lm9H v c = at_lm9W v c.
Proof. unfold at_lm9H, at_lm9W. rewrite try_jump9H_eq. exact eq_refl. Qed.
Definition m9LH (sc : lscfg) : option (lscfg * N) :=
  match sc with
  | ((c, []), ZL) =>
    let '(_, LL, _, _) := c in
    if len2 LL then
      match mklmvW c with
      | Some v => match at_lm9H v c with Some (c', k) => Some (((c', []), ZL), k) | None => None end
      | None => None
      end
    else None
  | _ => None
  end.
Lemma m9LH_eq x : m9LH x = m9LW x.
Proof.
  destruct x as [[c Z] ZL]. destruct c as [[[q LL] s] RR]. unfold m9LH, m9LW.
  destruct Z; [|exact eq_refl]. destruct (len2 LL); [|exact eq_refl]. destruct (mklmvW _) as [v|]; [|exact eq_refl].
  rewrite at_lm9H_eq. exact eq_refl.
Qed.
Lemma liftLRW_ext g g' guard x : (forall v c, g' v c = g v c) -> liftLRW g' guard x = liftLRW g guard x.
Proof.
  intro H. destruct x as [[c Z] ZL]. destruct c as [[[q LL] s] RR]. unfold liftLRW.
  destruct (len2 LL); [|exact eq_refl]. destruct (mklmvSW _) as [v|]; [|exact eq_refl]. rewrite H. exact eq_refl.
Qed.
Definition e_m9H : lsmac := orF m9LH (orF (liftLRW at_lm9H atG) (orF lin3s15_lift.fbLR m9fbL)).
Lemma e_m9H_eq x : e_m9H x = e_m9W x.
Proof.
  unfold e_m9H, e_m9W. apply orF_ext; [apply m9LH_eq|]. apply orF_ext; [|exact eq_refl]. apply liftLRW_ext. exact at_lm9H_eq.
Qed.
Definition entH (vmin : nat) (j : N) : lsmac :=
  if (j =? 99)%N then fo e_m9H else if (j =? 302)%N then fo e_m9H else if (j =? 499)%N then fo e_m9H else if (j =? 332)%N then fo e_m9H
  else entW vmin j.
Lemma entH_eqW vmin j x : entH vmin j x = entW vmin j x.
Proof.
  unfold entH, entW.
  destruct (j =? 99)%N; [apply fo_ext, e_m9H_eq|]. destruct (j =? 302)%N; [apply fo_ext, e_m9H_eq|].
  destruct (j =? 499)%N; [apply fo_ext, e_m9H_eq|]. destruct (j =? 332)%N; [apply fo_ext, e_m9H_eq|]. exact eq_refl.
Qed.
Lemma entH_eq vmin j x : entH vmin j x = ent vmin j x.
Proof. rewrite entH_eqW. apply entW_eq. Qed.
Lemma child10_D c : lin3s9_child.try_child10 c = lin3c4_cchild.try_child9D c.
Proof.
  unfold lin3s9_child.try_child10, lin3c4_cchild.try_child9D.
  rewrite lin3s9_child.try_child10F_eq, lin3c4_cchild.try_child9FD_eq. exact eq_refl.
Qed.
Definition res13D (v : lmv) (c : rcfg) : option (rcfg * N) :=
  if lin3s10_lm.resumeGuard_v v then
    match lin3s14_rmac2.m9X v c with
    | Some (c1, k1) =>
      match lin3s11_frame.mklmvS c1 with
      | Some v1 =>
        if (rlen 2 (vR v1) && lin3s14_rmac2.childG v1)%bool then
          match lin3s5_resume.orM lin3m3_ovf.try_bcovf
                  (lin3s5_resume.orM lin3c4_cchild.try_child9D lin3s5_child.try_child2) c1 with
          | Some (c2, k2) => Some (c2, (k1 + k2)%N)
          | None => None
          end
        else None
      | None => None
      end
    | None => None
    end
  else None.
Lemma res13D_eq v c : res13D v c = res13X v c.
Proof.
  unfold res13D, res13X. destruct (lin3s10_lm.resumeGuard_v v); [|exact eq_refl].
  destruct (lin3s14_rmac2.m9X v c) as [[c1 k1]|]; [|exact eq_refl]. destruct (lin3s11_frame.mklmvS c1) as [v1|]; [|exact eq_refl].
  destruct (rlen 2 (vR v1) && lin3s14_rmac2.childG v1)%bool; [|exact eq_refl].
  unfold lin3s5_resume.orM. rewrite child10_D. exact eq_refl.
Qed.
Definition try_resume13D_s : smac := fun sc => let '(c, Z) := sc in
  match lin3s11_frame.mklmvS c with
  | Some v => match res13D v c with Some (c', k) => Some ((c', Z), k) | None => None end
  | None => None
  end.
Lemma try_resume13D_s_eq sc : try_resume13D_s sc = try_resume13_s sc.
Proof.
  destruct sc as [c Z]. unfold try_resume13D_s, try_resume13_s. destruct (lin3s11_frame.mklmvS c) as [v|]; [|exact eq_refl].
  rewrite res13D_eq. exact eq_refl.
Qed.
Theorem try_resume13D_s_sound : SMSound try_resume13D_s.
Proof. intros a b k H. rewrite try_resume13D_s_eq in H. exact (try_resume13_s_sound a b k H). Qed.
