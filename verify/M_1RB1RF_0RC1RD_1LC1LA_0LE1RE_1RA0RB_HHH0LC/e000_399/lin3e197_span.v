From BusyCoq Require BB62 Helper TM.
From L3 Require lin3c1_entry.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3d25_train lin3w_wipe lin3d27_death lin3d31_child lin3e16_res lin3e35_kap lin3e36_res lin3e78_old lin3e96_ind lin3e137_cnt lin3e82_word lin3e136_gap.
Import ListNotations.
From L3 Require Import lin3e196_born lin3e98_train lin3c3_marker lin3e197_turn lin3e197_bounds lin3e197_dash lin3e136_d1 lin3e12_place lin3c9_glue lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition leave m (irr:bool) L gd R n h b K x Z j :=
  let ka := S m + 2 in let i := if irr then 1 else 0 in
  let l := resN L (List.map (lin3e78_old.chk ka) (seq (S (S i)) (cntA m irr - 2))) in
  let parent := ls l (c7toks (keyE h) b ++ K ++ [0;3+n]) in
  cfgR (ls parent [2;x]) j (regP [0] Z) (tc t1 *> [S0]^^gd *> R).
Definition opening_result ka i X n h b K c x Z j :=
  let p := P0K ka in let G := left_gap ka i c in
  opening_data ka i X n h b K c /\ drop_spec p G x /\ out_spec p G Z j.
Theorem uniform_exit m (irr:bool) :
 let ka := S m + 2 in let i := if irr then 1 else 0 in
 exists X n h b K c x Z j, opening_result ka i X n h b K c x Z j /\
   forall Fb gd R, exists L, DthAt m Fb irr gd R -[tm]->+ leave m irr L gd R n h b K x Z j.
Proof.
  intros ka i. destruct (uniform_child m irr) as (X & n & h & b & K & c & D & T).
  assert (H : 3<=ka) by (unfold ka;lia).
  assert (I : i<=i0K ka) by (unfold i,i0K;destruct irr;lia).
  pose proof (enabled ka i c H I (proj1 (proj2 (proj2 D)))) as A.
  destruct (child_path _ _ A) as (Z & j & E & B).
  destruct (B 0inf 0inf) as (x & F & _).
  exists X,n,h,b,K,c. exists x,Z,j. split; [exact (conj D (conj F E))|].
  intros Fb gd R. destruct (T Fb gd R) as (L & S0r). exists L.
  set (l := resN L (List.map (lin3e78_old.chk ka) (seq (S (S i)) (cntA m irr - 2)))).
  destruct (B (ls l (c7toks (keyE h) b ++ K ++ [0;3+n])) ([S0]^^gd *> R)) as (y & J & R2).
  assert (x=y) by (unfold drop_spec in *;lia). subst y.
  eapply progress_trans; [exact S0r|exact R2].
Qed.
Lemma wide_floor p G : permit p G ->
  (12*Z.of_nat (wide p) <= afterE p G)%Z.
Proof.
  intro H. destruct (shrink_info _ _ H) as (M & E & U).
  destruct (AnyE_dts (p-1) (afterI p G) (N.of_nat (shrink p G))
    (12 * Z.of_nat (p+(p-1)+2))%Z M ltac:(lia) ltac:(unfold afterI;lia)) as (_ & T & _).
  unfold afterE,wide. destruct H. lia.
Qed.
Definition toll p G :=
 (afterE p G + p4 (S (wide p)) + 8*Z.of_nat (Lp (wide p-1)) + 8)%Z.
Definition top_exit p G :=
 (Z.of_nat (span p G) + afterE p G + p4 (S (wide p)) - 4*Z.of_nat (wide p) - 4)%Z.
Definition behind q g r :=
  [S0]^^(6*Lp (q-1)) *> trainR (dtr (q-1)) (mk6 *> [S0]^^6 *> Ddeath *> [S0]^^g *> r).
Theorem large_death p G Z j gd : permit p G -> out_spec p G Z j ->
  (toll p G <= Z.of_nat gd)%Z ->
  forall l r, exists y,
  cfgR l j (regP [0] Z) (tc t1 *> [S0]^^gd *> r) -[tm]->+
    lin3w_wipe.CHr l [2;y] [Tp] (behind (wide p) (Z.to_nat (Z.of_nat gd - toll p G)) r) /\
    Z.of_nat y = top_exit p G /\ 2<=y.
Proof.
 intros H (L & E & B) U l r.
 pose proof (wide_floor _ _ H) as Y. pose proof (proj1 H) as P.
 assert (Q : 2<=wide p) by (unfold wide;lia).
 assert (F : (0<=p4 (S (wide p)))%Z) by (rewrite p4_Lp;lia).
 set (V := (afterE p G-Z.of_nat gd)%Z).
 assert (T : Rep (K1,[0],wide p,V) Z (N.of_nat gd)).
 { split; [intro J; rewrite J in L; cbn in L; lia|].
   split; [exact L|]. split; [reflexivity|]. unfold Eh,V. cbn [hv]. lia. }
 unfold toll in U.
 destruct (death_1 0 (wide p) _ _ _ Q T ltac:(unfold V;lia) ltac:(lia)
   ltac:(unfold gdead,V;lia) l j r) as (y & A & C).
 rewrite Nat2N.id in A.
 replace (gdead (wide p) V) with (Z.of_nat gd - toll p G)%Z in A by (unfold gdead,toll,V;lia).
 exists y. split.
 - replace (6*Lp (wide p-1)+2) with (2+6*Lp (wide p-1)) in A by lia.
   exact A.
 - unfold top_exit, V in *. lia.
Qed.
Lemma large_drop p G x : permit p G -> drop_spec p G x -> 2 <= x.
Proof.
 intros (P & B & L & U) H.
 pose proof (lift_cost p ltac:(lia)) as T.
 pose proof (W0_facts p ltac:(lia)) as (_ & J & _).
 pose proof (high p ltac:(lia)) as (M & _).
 pose proof (lin3c1_entry.Lp_ge5 p ltac:(lia)).
 pose proof (small_bk p ltac:(lia)).
 destruct (W0_facts p ltac:(lia)) as (_ & _ & _ & _ & _ & E).
 unfold drop_spec, shrink in H.
 rewrite !cl_P in H by (try discriminate; reflexivity). cbn [hc] in H.
 lia.
Qed.
Definition resume l A np x y r :=
 lin3w_wipe.cfgr l np (List.fold_left (fun w t => lin3r_round.wstep t w)
   ([2;y;2;x] ++ A) [Tp]) r.
Theorem parent_return p G Z j gd x A np l r :
 permit p G -> out_spec p G Z j -> drop_spec p G x -> Forall (le 2) A ->
 (toll p G <= Z.of_nat gd)%Z ->
 exists y, Z.of_nat y = top_exit p G /\
 cfgR (ls (ls l (A ++ [0;np])) [2;x]) j (regP [0] Z) (tc t1 *> [S0]^^gd *> r)
   -[tm]->+ resume l A np x y (behind (wide p) (Z.to_nat (Z.of_nat gd - toll p G)) r).
Proof.
  intros H J D T U. pose proof (large_drop _ _ _ H D) as B.
  destruct (large_death _ _ _ _ _ H J U (ls (ls l (A ++ [0;np])) [2;x]) r) as (y & R & E & Y).
  exists y. split; [exact E|].
  eapply progress_evstep_trans; [exact R|].
  pose proof (lin3w_wipe.resume_parent l np A [2;y;2;x] [Tp]
    (behind (wide p) (Z.to_nat (Z.of_nat gd - toll p G)) r)
    ltac:(repeat constructor;lia) T eq_refl) as W.
  unfold lin3w_wipe.CHr in *. rewrite lin3c9_glue.ls_app in W. exact W.
Qed.
