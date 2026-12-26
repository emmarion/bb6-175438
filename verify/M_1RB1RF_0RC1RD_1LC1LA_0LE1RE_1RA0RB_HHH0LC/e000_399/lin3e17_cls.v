From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3k_phi lin3r6_sym lin3r8_sym lin3r8_abs lin3r8_tab lin3r15_cont lin3r16_win lin3e12_cls.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Definition cit : cls := mkC 12%nat 2%nat 1%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kc S1 3%N; Kc S0 1%N; Kc S1 6%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kc S1 3%N; Kc S0 1%N; Kc S1 12%N; Kc S0 2%N; Kc S1 6%N; Kv S0 1%nat 0%N 0%N]) (mkB8 [(0%nat, 65%N); (1%nat, 4096%N)] [] [] [0%nat]) [PW8 23; PS8; PW8 16; PK8; PW8 23; PS8; PW8 31; PK8] (C, [Kc S0 2%N; Kv S1 0%nat 10%N 4%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Krs 0%nat; Kc S0 0%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S1 6%N; Kc S0 1%N; Kc S1 12%N; Kc S0 2%N; Kc S1 6%N; Kv S0 1%nat 4%N 4%N]) 93%N 0%nat.
Lemma cit_ok : tabOK [cit] = true. Proof. vm_compute. reflexivity. Qed.
Definition pit : rpd := Eval vm_compute in match rpOf cit with Some p => p | None => RP [] [] tE [] 0 0 [] tE [] [] end.
Lemma cit_rp : rpOf cit = Some pit.
Proof. vm_compute. reflexivity. Qed.
Lemma cit_bnd : cB cit = mkB8 [(0%nat, 65%N); (1%nat, 4096%N)] [] [] [0%nat].
Proof. vm_compute. reflexivity. Qed.
Lemma cit_law : RowLaw cit pit.
Proof. exact (rowLaw [cit] cit pit cit_ok (or_introl eq_refl) cit_rp). Qed.
Lemma cit_run l (c x : N) U rr : (65 <= c)%N -> (4096 <= x)%N -> Forall (fun d => (d <= 1)%nat) U ->
  cfgR l (N.to_nat c) (enc ([2%nat] ++ U ++ [1; 2; 1; 0; 1; 2; 1; 0; 0; 0; 2; 0]%nat)) (tc tE *> [S0]^^(N.to_nat x) *> rr) -[tm]->*
  cfgR l (N.to_nat (c + 6)) (enc ([2%nat] ++ U ++ [0; 0; 1; 0; 0; 0; 1; 0; 0; 0; 2; 0]%nat)) (tc tE *> [S0]^^(N.to_nat x) *> rr).
Proof.
  intros Hc Hx HU.
  set (e := mkEnv (fun v => match v with O => c | _ => x end) (fun _ => []) (fun _ => uToks U)).
  assert (Hw : wf8 (cB cit) e).
  { rewrite cit_bnd. split; [split; [|split]|].
    - cbn [bx]. repeat constructor; cbn; lia.
    - constructor.
    - cbn [bt ct cu app]. constructor; [|constructor]. cbn [eT e].
      eapply Forall_impl; [|exact (uToks_23' U HU)]. intros t [->| ->]; lia.
    - cbn [cu]. constructor; [|constructor]. exact (uToks_23' U HU). }
  destruct (cit_law e l rr U Hw eq_refl HU) as (t & Ht & R & D).
  cbn [pit pTop pLd pTl pRI pA pDd pLd' pTl' pRc pRO semL8 fold_right semI8] in R.
  unfold xv in R. cbn [ex e] in R.
  replace (N.to_nat (x + 0 - 0)) with (N.to_nat x) in R by lia.
  replace (N.to_nat (c + 10 - 4)) with (N.to_nat (c + 6)) in R by lia.
  replace (N.to_nat (x + 4 - 4)) with (N.to_nat x) in R by lia.
  apply multistep_evstep_iff. exists t. exact R.
Qed.
