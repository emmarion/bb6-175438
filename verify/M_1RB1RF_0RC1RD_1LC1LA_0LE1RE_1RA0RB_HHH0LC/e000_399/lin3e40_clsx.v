From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3k_phi lin3r2_halt lin3r6_sym lin3r8_sym lin3r8_abs lin3r8_tab lin3r15_cont lin3r16_win lin3e12_cls.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Definition cxb : cls := mkC 3%nat 2%nat 3%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 7%N; Kc S0 3%N; Kc S1 6%N; Kv S0 1%nat 0%N 0%N]) (mkB8 [(0%nat, 65%N); (1%nat, 4096%N)] [] [] [0%nat]) [PW8 23; PS8; PW8 67; PW8 68; PK8; PW8 23; PS8; PW8 16; PK8; PW8 23; PS8; PW8 59; PW8 13; PK8] (C, [Kc S0 2%N; Kv S1 0%nat 15%N 6%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S1 4%N; Kv S0 1%nat 2%N 10%N]) 292%N 0%nat.
Lemma cxb_ok : tabOK [cxb] = true. Proof. vm_compute. reflexivity. Qed.
Definition pxb : rpd :=
  RP [2%nat] [1; 1; 0]%nat t1 [lin3r8_sym.Kc S0 3; lin3r8_sym.Kc S1 6; Kv S0 1 0 0] 15 6
     [1; 1; 1; 1; 0]%nat t1 [] [Kv S0 1 2 10].
Lemma cxb_rp : rpOf cxb = Some pxb.
Proof. vm_compute. reflexivity. Qed.
Lemma cxb_bnd : cB cxb = mkB8 [(0%nat, 65%N); (1%nat, 4096%N)] [] [] [0%nat].
Proof. vm_compute. reflexivity. Qed.
Lemma cxb_law : RowLaw cxb pxb.
Proof. exact (rowLaw [cxb] cxb pxb cxb_ok (or_introl eq_refl) cxb_rp). Qed.
Lemma cxb_run l (c x : N) U rr : (65 <= c)%N -> (4096 <= x)%N -> Forall (fun d => (d <= 1)%nat) U ->
  exists t, (292 <= t)%nat /\
  cfgR l (N.to_nat c) (enc ([2%nat] ++ U ++ [1; 1; 0]%nat)) (tc t1 *> [S0]^^3 *> [S1]^^6 *> [S0]^^(N.to_nat x) *> rr) -[tm]->> t /
  cfgR l (N.to_nat (c + 9)) (enc ([2%nat] ++ U ++ [1; 1; 1; 1; 0]%nat)) (tc t1 *> [S0]^^(N.to_nat (x - 8)) *> rr) /\
  forall i ci, (i <= t)%nat ->
    cfgR l (N.to_nat c) (enc ([2%nat] ++ U ++ [1; 1; 0]%nat)) (tc t1 *> [S0]^^3 *> [S1]^^6 *> [S0]^^(N.to_nat x) *> rr) -[tm]->> i / ci ->
    ~ Dpat ci.
Proof.
  intros Hc Hx HU.
  set (e := mkEnv (fun v => match v with O => c | _ => x end) (fun _ => []) (fun _ => uToks U)).
  assert (Hw : wf8 (cB cxb) e).
  { rewrite cxb_bnd. split; [split; [|split]|].
    - cbn [bx]. repeat constructor; cbn; lia.
    - constructor.
    - cbn [bt ct cu app]. constructor; [|constructor]. cbn [eT e].
      eapply Forall_impl; [|exact (uToks_23' U HU)]. intros t [->| ->]; lia.
    - cbn [cu]. constructor; [|constructor]. exact (uToks_23' U HU). }
  destruct (cxb_law e l rr U Hw eq_refl HU) as (t & Ht & R & D).
  exists t.
  cbn [pxb pTop pLd pTl pRI pA pDd pLd' pTl' pRc pRO semL8 fold_right semI8] in R, D.
  unfold xv in R, D. cbn [ex e] in R, D.
  replace (N.to_nat (x + 0 - 0)) with (N.to_nat x) in R, D by lia.
  replace (N.to_nat (c + 15 - 6)) with (N.to_nat (c + 9)) in R by lia.
  replace (N.to_nat (x + 2 - 10)) with (N.to_nat (x - 8)) in R by lia.
  split; [|split; [exact R|exact D]].
  assert (EK : N.to_nat (cK cxb) = 292%nat) by (vm_compute; reflexivity). rewrite EK in Ht. exact Ht.
Qed.
Definition cxf : cls := mkC 6%nat 2%nat 3%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 7%N; Kc S0 3%N; Kc S1 6%N; Kv S0 1%nat 0%N 0%N]) (mkB8 [(0%nat, 65%N); (1%nat, 4096%N)] [] [] [0%nat]) [PW8 23; PS8; PW8 94; PW8 68; PK8; PW8 23; PS8; PW8 31; PK8; PW8 23; PS8; PW8 74; PW8 13; PK8] (C, [Kc S0 2%N; Kv S1 0%nat 15%N 6%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S1 4%N; Kv S0 1%nat 2%N 10%N]) 349%N 0%nat.
Lemma cxf_ok : tabOK [cxf] = true. Proof. vm_compute. reflexivity. Qed.
Definition pxf : rpd :=
  RP [2%nat] [0; 0; 2; 1; 1; 0]%nat t1 [lin3r8_sym.Kc S0 3; lin3r8_sym.Kc S1 6; Kv S0 1 0 0] 15 6
     [1; 1; 0; 1; 1; 1; 1; 0]%nat t1 [] [Kv S0 1 2 10].
Lemma cxf_rp : rpOf cxf = Some pxf.
Proof. vm_compute. reflexivity. Qed.
Lemma cxf_bnd : cB cxf = mkB8 [(0%nat, 65%N); (1%nat, 4096%N)] [] [] [0%nat].
Proof. vm_compute. reflexivity. Qed.
Lemma cxf_law : RowLaw cxf pxf.
Proof. exact (rowLaw [cxf] cxf pxf cxf_ok (or_introl eq_refl) cxf_rp). Qed.
Lemma cxf_run l (c x : N) U rr : (65 <= c)%N -> (4096 <= x)%N -> Forall (fun d => (d <= 1)%nat) U ->
  exists t, (349 <= t)%nat /\
  cfgR l (N.to_nat c) (enc ([2%nat] ++ U ++ [0; 0; 2; 1; 1; 0]%nat)) (tc t1 *> [S0]^^3 *> [S1]^^6 *> [S0]^^(N.to_nat x) *> rr) -[tm]->> t /
  cfgR l (N.to_nat (c + 9)) (enc ([2%nat] ++ U ++ [1; 1; 0; 1; 1; 1; 1; 0]%nat)) (tc t1 *> [S0]^^(N.to_nat (x - 8)) *> rr) /\
  forall i ci, (i <= t)%nat ->
    cfgR l (N.to_nat c) (enc ([2%nat] ++ U ++ [0; 0; 2; 1; 1; 0]%nat)) (tc t1 *> [S0]^^3 *> [S1]^^6 *> [S0]^^(N.to_nat x) *> rr) -[tm]->> i / ci ->
    ~ Dpat ci.
Proof.
  intros Hc Hx HU.
  set (e := mkEnv (fun v => match v with O => c | _ => x end) (fun _ => []) (fun _ => uToks U)).
  assert (Hw : wf8 (cB cxf) e).
  { rewrite cxf_bnd. split; [split; [|split]|].
    - cbn [bx]. repeat constructor; cbn; lia.
    - constructor.
    - cbn [bt ct cu app]. constructor; [|constructor]. cbn [eT e].
      eapply Forall_impl; [|exact (uToks_23' U HU)]. intros t [->| ->]; lia.
    - cbn [cu]. constructor; [|constructor]. exact (uToks_23' U HU). }
  destruct (cxf_law e l rr U Hw eq_refl HU) as (t & Ht & R & D).
  exists t.
  cbn [pxf pTop pLd pTl pRI pA pDd pLd' pTl' pRc pRO semL8 fold_right semI8] in R, D.
  unfold xv in R, D. cbn [ex e] in R, D.
  replace (N.to_nat (x + 0 - 0)) with (N.to_nat x) in R, D by lia.
  replace (N.to_nat (c + 15 - 6)) with (N.to_nat (c + 9)) in R by lia.
  replace (N.to_nat (x + 2 - 10)) with (N.to_nat (x - 8)) in R by lia.
  split; [|split; [exact R|exact D]].
  assert (EK : N.to_nat (cK cxf) = 349%nat) by (vm_compute; reflexivity). rewrite EK in Ht. exact Ht.
Qed.
