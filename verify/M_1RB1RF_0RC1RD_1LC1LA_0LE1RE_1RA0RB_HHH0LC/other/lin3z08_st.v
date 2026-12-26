From BusyCoq Require BB62 TM.
From L3 Require lin3e22_val2 lin3e23_val2 lin3e25_far2 lin3e25_memo2 lin3e25_seg2 lin3s2_level0 lin3s2_train.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3k_phi lin3e57_fun lin3e65_lock.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require lin3e23_val2 lin3e25_far2.
From L3 Require Import lin3e65_lock.
From L3 Require Import lin3e56_memo lin3e23_end lin3b2_rle lin3e72_ind.
From L3 Require Import lin3e56_memo lin3e56_k3 lin3e23_end lin3b1_jump lin3t_round lin3e74_rec  lin3b2_rle lin3b2_sim lin3s11_tape lin3s14_ltape lin3s3_ret lin3e25_sim lin3e25_ck2 lin3e25_win lin3z08_run.
Local Open Scope Z_scope.
Local Open Scope N_scope.
Module M2 := lin3e25_memo2.
Local Notation Start3 R := (lin3e23_end.Start (lp (seqL 0)) (map N.to_nat (lTkA (seqL 0))) (Z.to_N (lin3e23_end.G0Z (lp (seqL 0)) (KfL (lp (seqL 0))) (0 + 1 + 2)))
     lin3e23_val2.Fb00_e2 R).
Local Notation Far3 := (den lin3e25_far2.Xfar 0inf).
Lemma start_view (p : nat) LA Tk Dg WA G Fb X LL RR Z :
  left_split LA = Some (2, stackN Tk ++ KAR) -> lin3s2_train.memOK (S p) Dg = true ->
  (forall T, strip (rle_cells (S0 :: flat (enc Dg) ++ tc t1)) (WA ++ T) = Some T) ->
  LL = LA -> RR ++ matI Z = WA ++ (S0, G) :: trN (hcN (p - 1)) (DdR ++ (S0, Fb) :: X) ->
  sdenL (((C, LL, S1, RR), Z), []) = lin3e23_end.Start p (map N.to_nat Tk) G Fb (den X 0inf).
Proof.
  intros HL HM HS -> HR.
  rewrite sdenL_eq. cbn [matL den]. rewrite <- lin3b2_sim.den_app, HR.
  pose proof (member_cfg LA _ Tk Dg (S p) _ HL HM (HS ((S0, G) :: trN (hcN (p - 1)) (DdR ++ (S0, Fb) :: X)))) as E.
  rewrite denote_eq in E. rewrite E.
  cbn [den]. rewrite trN_den, hcN_eq, DdR_den. cbn [den]. reflexivity.
Qed.
Definition G3 : N := Z.to_N (lin3e23_end.G0Z 242 lin3e22_val2.K_e2 3).
Definition fullS (z : lscfg) : bool :=
  match z with
  | (((C, LL, S1, RR), Z), []) =>
     lin3s2_level0.runs_eqb LL M2.LA1 &&
     lin3s2_level0.runs_eqb (RR ++ matI Z) (M2.WA1r ++ (S0, G3) :: trN (hcN (242 - 1)) (DdR ++ (S0, lin3e23_val2.Fb00_e2) :: lin3e25_far2.Xfar))
  | _ => false
  end.
Lemma fullS_ok z : fullS z = true ->
  sdenL z = lin3e23_end.Start 242 (map N.to_nat M2.TkA) G3 lin3e23_val2.Fb00_e2 (den lin3e25_far2.Xfar 0inf).
Proof.
  destruct z as [[[[[q LL] hs] RR] Z] ZL]. unfold fullS.
  destruct q; try discriminate. destruct hs; try discriminate. destruct ZL; try discriminate.
  intro H. apply andb_prop in H as [H1 H2].
  apply lin3s2_level0.runs_eqb_eq in H1. apply lin3s2_level0.runs_eqb_eq in H2.
  exact (start_view 242 M2.LA1 M2.TkA M2.DgA M2.WA1r G3 lin3e23_val2.Fb00_e2 lin3e25_far2.Xfar LL RR Z M2.splitA M2.memA_ok M2.stripA H1 H2).
Qed.
Lemma start3_form R :
  Start3 R = lin3e23_end.Start 242 (map N.to_nat M2.TkA) G3 lin3e23_val2.Fb00_e2 R.
Proof.
  assert (E2 : lTkA lv3 = M2.TkA) by (apply lin3e57_fun.lN_eqb_true; vm_compute; reflexivity).
  assert (E3 : KfL 242 = lin3e22_val2.K_e2) by (vm_compute; reflexivity).
  rewrite seq0_eq. change (lp lv3) with 242%nat. rewrite E2, E3. reflexivity.
Qed.
Definition s19 : lscfg := ((ck19, []), []).
Definition scS : list N := [499; 26; 437; 24; 18; 407; 25; 15; 499; 499; 27; 27; 2; 499; 27; 2; 422; 2; 422; 2000240; 2; 422; 2; 422;
 1000001; 499; 16; 499; 437; 24; 18; 4; 2; 422; 2; 422; 1000001; 2000240; 2; 422; 2; 422; 1000002; 499; 16; 499; 437; 24;
 18; 336; 499; 16; 18; 437; 25; 4; 2; 422; 2; 422; 1000002; 2000240; 2; 422; 2; 422; 1000003; 499; 16; 499; 437; 24;
 18; 4; 2; 422; 2; 422; 1000003; 2000240; 2; 422; 2; 422; 1000004; 499; 16; 499; 437; 24; 18; 336; 2000968; 2; 422; 2;
 422; 1000004; 2000240; 2; 422; 2; 422; 1000005; 499; 16; 499; 437; 24; 18; 4; 2; 422; 2; 422; 1000004; 2000240; 2; 422; 2;
 499; 499; 499; 499; 27; 20; 427; 27; 2; 15; 499; 499; 27; 27; 2; 499; 27; 27; 2; 499; 407; 499; 26; 499;
 26; 499; 26; 499; 26; 499; 16; 26; 499; 16; 499; 437; 24; 18; 407; 499; 499; 499; 27; 20; 427; 27; 2; 15;
 499; 499; 27; 27; 2; 499; 27; 27; 2; 18; 407; 499; 16; 18; 499; 26; 437; 24; 18; 499; 499; 27; 20; 27;
 27; 2; 15; 499; 499; 27; 27; 2; 499; 27; 27; 2; 340; 418; 407; 340; 407; 340; 25; 499; 499; 499; 499; 499;
 499; 499; 499; 499; 499; 499; 499; 499; 499; 499; 499; 499; 499; 499; 499; 499; 499; 0; 10; 10; 10; 11; 12; 11;
 18; 499; 26; 15; 13; 9; 4; 0; 10; 10; 10; 11; 12; 11; 18; 499; 26; 15; 13; 9; 336; 2000242; 0; 10;
 10; 10; 11; 12; 11; 18; 499; 26; 15; 13; 9; 4; 0; 10; 10; 10; 11; 12; 11; 18; 499; 26; 15; 13;
 9; 336; 499; 26; 15]%N.
Definition zs : lscfg := runL scS s19.
Lemma zs_view : fullS zs = true.
Proof. vm_cast_no_check (eq_refl true). Time Qed.
Lemma s19_den : sdenL s19 = denote ck19.
Proof. unfold s19. destruct ck19 as [[[q LL] s] RR]. rewrite sdenL_eq, denote_eq. reflexivity. Qed.
Lemma blank_s19 : c0 -[tm]->* sdenL s19.
Proof. exact (eq_ind _ (fun c => c0 -[tm]->* c) lin3e25_seg2.blank_ck19 _ (eq_sym s19_den)). Time Qed.
Lemma s19_zs : sdenL s19 -[tm]->* sdenL zs.
Proof. exact (runL_ok scS s19). Time Qed.
Lemma zs_den : sdenL zs = lin3e23_end.Start 242 (map N.to_nat M2.TkA) G3 lin3e23_val2.Fb00_e2 (den lin3e25_far2.Xfar 0inf).
Proof. exact (fullS_ok zs zs_view). Time Qed.
Lemma zs_start3 : sdenL zs = Start3 Far3.
Proof. exact (eq_trans zs_den (eq_sym (start3_form (den lin3e25_far2.Xfar 0inf)))). Time Qed.
Theorem blank_start3 : c0 -[tm]->* Start3 Far3.
Proof. exact (evstep_trans _ _ _ _ blank_s19 (eq_ind (sdenL zs) (fun c => sdenL s19 -[tm]->* c) s19_zs _ zs_start3)). Time Qed.
