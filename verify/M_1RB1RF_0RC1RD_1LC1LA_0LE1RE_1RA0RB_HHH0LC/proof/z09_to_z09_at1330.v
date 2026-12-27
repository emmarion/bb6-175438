(* 4 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 b2_to_r6_sym c1_to_e25_sim c1_to_z09_cross c1_to_z09_fold d27_to_e65_tail d40_to_r20_jumpc e16_to_e16_chk
 e3_to_e25_win5 e4_to_scout1_wlift s14_to_z09_eng s2_f1_to_f1 z04_to_z09_start z09_fin_to_m9.
From L3 Require lin3z04_num4.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3zh_engine.
(* The one engine of the evaluated run, from the blank tape until late in level 4; the rest of level 4 follows by the general laws.
   A script is a list of codes; it is untrusted: every rule is proved sound, and a rule that does not apply stops the run (runN).
   Below 10000000: rule ruleN (the rules of lin3z09_eng.ruleY, and the basic rules, which "plain" applies to the tape written out).
   From 10000000 on: rule code - 10000000, then long regular trains are packed again.  From 20000000 on: code - 20000000 basic moves (baseN). *)
Import lin3r_rules lin3b1_jump lin3b2_rle lin3b2_sim lin3s4_sim lin3s10_lm lin3s11_tape lin3s14_ltape lin3s14_lmove lin3z09_fold lin3z09_eng.
Definition norm (x:lscfg) : rcfg := let '(((q,LL,s,RR),Z),ZL) := x in (q,LL++matL ZL,s,RR++matI Z).
Lemma norm_den x : denote (norm x) = sdenL x.
Proof. destruct x as [[[[[q LL] s] RR] Z] ZL]. rewrite sdenL_eq. unfold norm. rewrite denote_eq, !den_app. reflexivity. Qed.
Definition plain (f:mac) : lsmac := fun x => match f (norm x) with Some (c,k) => Some (((c,[]),[]),k) | None => None end.
Lemma plain_sound f : MSound f -> LSound (plain f).
Proof.
 intros H x y k E. unfold plain in E. destruct (f (norm x)) as [[c j]|] eqn:R;[|discriminate]. injection E as <- <-.
 rewrite <-(norm_den x), <-(norm_den ((c,[]),[])). destruct c as [[[q LL] s] RR]. cbn [norm matL matI]. rewrite !app_nil_r. exact (H _ _ _ R).
Qed.
Definition orE (f g:lsmac) : lsmac := fun x => match f x with Some r => Some r | None => g x end.
Lemma orE_sound f g : LSound f -> LSound g -> LSound (orE f g).
Proof. intros F G x y k. unfold orE. destruct (f x) as [r|] eqn:E;[intro H;injection H as ->;exact (F _ _ _ E)|apply G]. Qed.
Definition placeN : lsmac := fun x => match lin3s17_place.placeMove x with Some (y,_) => Some (y,0%N) | None => None end.
Lemma placeN_sound : LSound placeN.
Proof. intros x y k. unfold placeN. destruct (lin3s17_place.placeMove x) as [[z j]|] eqn:E;[|discriminate]. intro H. injection H as <- <-. exact (lin3s17_sim.ev_LB _ _ (lin3s17_place.placeMove_sound _ _ _ E)). Qed.
Definition trainN : mac := fun c => match lin3z09_m9.mklmvY c with Some v => lin3s13_konst.try_train_v13 v c | None => None end.
Lemma trainN_sound : MSound trainN.
Proof.
 intros c c' k. unfold trainN. rewrite lin3z09_m9.mklmvY_eq. destruct (mklmv c) as [v|] eqn:E;[|discriminate]. rewrite lin3s13_konst.try_train_v13_eq, (try_train_v_eq _ _ E). apply lin3s2_train.try_train_sound.
Qed.
Definition placeS : lsmac := fun x => match lin3c7_place.placeMoveSW x with Some (y,_) => Some (y,0%N) | None => None end.
Lemma placeS_sound : LSound placeS.
Proof. intros x y k. unfold placeS. destruct (lin3c7_place.placeMoveSW x) as [[z j]|] eqn:E;[|discriminate]. intro H. injection H as <- <-. exact (lin3s17_sim.ev_LB _ _ (lin3c7_place.placeMoveSW_sound _ _ _ E)). Qed.
Lemma bc_sound : MSound lin3c1_cfast2.try_bcovf2.
Proof. intros c c' k H. rewrite lin3c1_cfast2.try_bcovf2_eq in H. exact (lin3m3_ovf.try_bcovf_sound _ _ _ H). Qed.
Definition ruleN (j:N) : lsmac :=
 (if j =? 0 then plain lin3e46_kern.try_ret2K
  else if j =? 4 then plain lin3c1_cfast2.try_bcovf2
  else if j =? 5 then orE (lin3e47_frame.fo (lin3z04_vdstruct.lift0 lin3c1_cfast2.try_bcovf2)) (ruleY 404)
  else if j =? 10 then plain lin3s2_level0.try_L0
  else if j =? 11 then plain lin3s2_ax.try_AX
  else if j =? 12 then plain (lin3s2_frame.try_frame lin3s2_f1.tbl1)
  else if j =? 13 then plain trainN
  else if j =? 27 then plain lin3r4_loc.try_loc
  else if j =? 619 then lin3s22_ident.wl19
  else if (5000000 <=? j) && (j <? 6000000) then foY placeS
  else if j =? 1 then plain lin3e1b_sim9.move9
  else if j =? 6 then plain lin3s3_vdesc.try_vdesc
  else if j =? 8 then plain lin3s6_kd.try_death3
  else if j =? 23 then plain lin3s5_vdesc.try_vdesc2
  else if j =? 340 then orE (ruleY j) lin3e47_frame.peelT
  else if j =? 341 then lin3e47_frame.vdescT 64
  else if j =? 324 then lin3z04_vdstruct.vd3S
  else if j =? 325 then lin3z04_vdstruct.fb2S
  else if (j =? 334) || (j =? 308) then lin3e47_frame.e_fb
  else if (2000000 <=? j) && (j <? 3000000) then orE (ruleY j) (foY placeN)
  else ruleY j)%N.
Lemma ruleN_sound j : LSound (ruleN j).
Proof.
 unfold ruleN. repeat match goal with |- LSound (if ?b then _ else _) => destruct b end;try (simple apply plain_sound).
 - intros c c' k H. rewrite lin3e46_kern.try_ret2K_eq in H. exact (lin3s4_ret2.try_ret2_sound _ _ _ H).
 - exact bc_sound.
 - exact (orE_sound _ _ (lin3e47_frame.fo_sound _ (lin3z04_vdstruct.lift0_sound _ bc_sound)) (ruleY_sound 404)).
 - exact lin3s2_level0.try_L0_sound.
 - exact lin3s2_ax.try_AX_sound.
 - intros c c' k. exact (lin3s2_frame.try_frame_sound _ c c' k lin3s2_f1.tbl1_ok).
 - exact trainN_sound.
 - exact lin3r4_loc.try_loc_sound.
 - exact lin3s22_ident.wl19_sound.
 - exact (foY_sound _ placeS_sound).
 - exact lin3e1b_sim9.move9_sound.
 - exact lin3s3_vdesc.try_vdesc_sound.
 - exact lin3s6_kd.try_death3_sound.
 - exact lin3s5_vdesc.try_vdesc2_sound.
 - exact (orE_sound _ _ (ruleY_sound j) lin3e47_frame.peelT_sound).
 - exact (lin3e47_frame.vdescT_sound 64).
 - exact lin3z04_vdstruct.vd3S_sound.
 - exact lin3z04_vdstruct.fb2S_sound.
 - exact lin3e47_frame.e_fb_sound.
 - exact (orE_sound _ _ (ruleY_sound j) (foY_sound _ placeN_sound)).
 - exact (ruleY_sound j).
Qed.
(* the three basic moves of the first stretch, n times *)
Fixpoint baseN (n:nat) (x:lscfg) : lscfg := match n with O => x | S m => match orE (ruleN 402) (orE (ruleN 27) (ruleN 1)) x with Some (y,_) => baseN m y | None => x end end.
Definition ev (x y:lscfg) := sdenL x -[tm]->* sdenL y.
Lemma step_ok f x y k : LSound f -> f x = Some (y,k) -> ev x y.
Proof. intros F E. exact (lin3e11_left.LB_ev _ _ _ (F _ _ _ E)). Qed.
Lemma baseN_ok n : forall x, ev x (baseN n x).
Proof.
 induction n as [|n IH];intro x;cbn [baseN];[apply evstep_refl|].
 destruct (orE _ _ x) as [[y k]|] eqn:E;[|apply evstep_refl].
 exact (evstep_trans _ _ _ _ (step_ok _ _ _ _ (orE_sound _ _ (ruleN_sound 402) (orE_sound _ _ (ruleN_sound 27) (ruleN_sound 1))) E) (IH y)).
Qed.
Definition entN (e:N) : lsmac := (if e <? 10000000 then ruleN e else foY (ruleN (e - 10000000)))%N.
Lemma entN_sound e : LSound (entN e).
Proof. unfold entN. destruct (e <? 10000000)%N;[|apply foY_sound];apply ruleN_sound. Qed.
(* a code from 20000000 on: that many basic moves; from 10000000 on: the rule, then the fold *)
Fixpoint runN (sc:list N) (x:lscfg) : lscfg := match sc with [] => x | j::sc' =>
 if (20000000 <=? j)%N then runN sc' (baseN (N.to_nat (j - 20000000)) x) else match entN j x with Some (y,_) => runN sc' y | None => x end end.
Theorem runN_ok sc : forall x, sdenL x -[tm]->* sdenL (runN sc x).
Proof.
 induction sc as [|j sc IH];intro x;cbn [runN];[apply evstep_refl|]. destruct (20000000 <=? j)%N.
 - exact (evstep_trans _ _ _ _ (baseN_ok _ x) (IH _)).
 - destruct (entN j x) as [[y k]|] eqn:E;[|apply evstep_refl]. exact (evstep_trans _ _ _ _ (step_ok _ _ _ _ (entN_sound j) E) (IH y)).
Qed.
End lin3zh_engine.

Module lin3z09_same.
(* For the seams between the parts of level 4's run: the end of the start's left list, and a test that two states are equal. *)
Import lin3b2_rle lin3s11_tape lin3s14_ltape lin3z04_num4 lin3z09_start.
Local Open Scope N_scope.
Definition startEnd (m : nat) : list run := chunksY d_P d_cn d_s d_d (Nat.iter (d_cnt - m) (fun g => 16 * g + d_d) d_g) m d_L.
(* Numbers by law: part c i j e l = c * 1021^i * q^j * 2^e * the product of the (a + b * 2^d) in l; law A G = (the sum of the c * 2^e in A and of the parts G) / 15. *)
Definition part (c : Z) (i j : nat) (e : Z) (l : list (Z * Z * Z)) : Z :=
  (Z.shiftl (fold_left (fun x '(a, b, d) => a * x + Z.shiftl (b * x) d) l (Nat.iter j (Z.mul 273269653501) (Nat.iter i (Z.mul 1021) c))) e)%Z.
Definition law (A : list (Z * Z)) (G : list Z) : Z :=
  (fold_right Z.add (fold_right (fun '(c, e) x => Z.shiftl c e + x) 0 A) G / 15)%Z.
Definition num (A : list (Z * Z)) (G : list Z) : N := Z.to_N (law A G).
Arguments part c%Z (i j)%nat e%Z l%list. Arguments law A%list G%list. Arguments num A%list G%list.
Definition runb (x y : run) : bool := match x, y with (S0, n), (S0, m) | (S1, n), (S1, m) => n =? m | _, _ => false end.
Lemma runb_ok x y : runb x y = true -> x = y.
Proof. destruct x as [[] n], y as [[] m]; cbn; intro H; try discriminate; apply N.eqb_eq in H; subst; reflexivity. Qed.
Definition itb (x y : titem) : bool :=
  match x, y with TRun r, TRun s => runb r s | TReg p m, TReg q n => if Nat.eqb p q then Nat.eqb m n else false | _, _ => false end.
Lemma itb_ok x y : itb x y = true -> x = y.
Proof.
  destruct x as [r|p m], y as [s|q n]; cbn; try discriminate; [intro H; apply runb_ok in H; subst; reflexivity|].
  destruct (Nat.eqb_spec p q); [|discriminate]. intro H. apply Nat.eqb_eq in H. subst. reflexivity.
Qed.
Fixpoint lisb {A} (e : A -> A -> bool) (l m : list A) : bool :=
  match l, m with [], [] => true | x :: l, y :: m => if e x y then lisb e l m else false | _, _ => false end.
Lemma lisb_ok {A} (e : A -> A -> bool) (H : forall x y, e x y = true -> x = y) l : forall m, lisb e l m = true -> l = m.
Proof. induction l as [|x l IH]; intros [|y m]; cbn; try discriminate; [reflexivity|]. destruct (e x y) eqn:E; [|discriminate]. intro K. rewrite (H _ _ E), (IH _ K). reflexivity. Qed.
Definition stateb (x y : lscfg) : bool :=
  match x, y with ((C, U, S1, V, Z), []), ((C, U', S1, V', Z'), []) => if lisb runb V V' then if lisb itb Z Z' then lisb runb U U' else false else false | _, _ => false end.
Lemma stateb_ok x y : stateb x y = true -> x = y.
Proof.
  destruct x as [[[[[q U] s] V] Z] ZL], y as [[[[[q' U'] s'] V'] Z'] ZL']. unfold stateb.
  destruct q, s, ZL; try discriminate; destruct q', s', ZL'; try discriminate.
  destruct (lisb runb V V') eqn:E1; [|discriminate]. destruct (lisb itb Z Z') eqn:E2; [|discriminate]. intro E3.
  apply (lisb_ok _ runb_ok) in E1, E3. apply (lisb_ok _ itb_ok) in E2. subst. reflexivity.
Qed.
End lin3z09_same.

Module lin3z09_parts.
(* To cut a run into parts: runN stops silently at a code that does not apply; runP is the same run, but answers None there. *)
Import lin3s14_ltape lin3zh_engine lin3z09_same.
Fixpoint runP (sc : list N) (x : lscfg) : option lscfg := match sc with [] => Some x | j :: sc' =>
  if (20000000 <=? j)%N then runP sc' (baseN (N.to_nat (j - 20000000)) x) else match entN j x with Some (y, _) => runP sc' y | None => None end end.
Definition runTo (sc : list N) (x y : lscfg) : bool := match runP sc x with Some z => stateb z y | None => false end.
Lemma runTo_ok a b x y : runTo a x y = true -> runN (a ++ b) x = runN b y.
Proof.
  unfold runTo. destruct (runP a x) as [z|] eqn:E; [|discriminate]. intro H. apply stateb_ok in H. subst z.
  revert x E. induction a as [|j a IH]; intros x E; cbn [runP] in E; cbn [app runN]; [congruence|].
  destruct (20000000 <=? j)%N; [exact (IH _ E)|]. destruct (entN j x) as [[z k]|]; [exact (IH _ E)|discriminate].
Qed.
End lin3z09_parts.

Module lin3z09_at1330.
(* The state of level 4's run after 1,330 of its moves, written by a program; nothing is assumed, lin3z09_run_a computes that the run is there.
   How the numbers are written (parts with 1021 and q, chains from d_gd) is explained in lin3z09_half.v. *)
Import lin3b2_rle lin3s11_tape lin3s14_ltape lin3z04_num4 lin3z09_same.
Local Open Scope N_scope.
Local Notation a := (pair S0).
Local Notation b := (pair S1).
Local Infix "@" := pair (at level 40, only parsing).
Local Open Scope Z_scope.
Local Notation p := part.
Local Definition l0 : list (Z * Z * Z) := [(1, 5, 1961); (1, -15, 3923); (1, -255, 7847); (1, -261375, 15691)].
Local Definition l1 : list (Z * Z * Z) := [(1, 5, 1961); (1, -15, 3923)].
Local Definition s0 : list (Z * Z) := [2459625 @ 0; 225 @ 1963; 45 @ 7846; 15 @ 31381].
Local Definition s1 : list (Z * Z) := [246039 @ 0; 45 @ 1962; 15 @ 7845].
Local Definition w0 : N := num [(-61431) @ 1; 69903 @ 754; (-45) @ 1961; 349515 @ 2715]
 [].
Local Definition w1 : N := num [(-170165) @ 0; (-11487393) @ 746; (-15) @ 1962; (-57436965) @ 2707; (-40939) @ 3923; (-675729) @ 4669; (-15) @ 5884; (-3378645) @ 6630; 11 @ 7845]
 [].
Local Definition w2 : N := num [246039 @ 0; 34462179 @ 738; 45 @ 1962; 172310895 @ 2699; (-516932685) @ 4661; (-2584663425) @ 6622; 15 @ 7845]
 [].
Local Definition w3 : N := num s1
 [p 34462179 1 0 730 l1].
Local Definition w4 : N := num s1
 [p 34462179 2 0 722 l1].
Local Definition w5 : N := num s1
 [p 34462179 3 0 714 l1].
Local Definition w6 : N := num s1
 [p 34462179 4 0 706 l1].
Local Definition w7 : N := num s1
 [p 34462179 5 0 698 l1].
Local Definition w8 : N := num s1
 [p 34462179 6 0 690 l1].
Local Definition w9 : N := num s1
 [p 34462179 7 0 682 l1].
Local Definition w10 : N := num s1
 [p 34462179 8 0 674 l1].
Local Definition w11 : N := num s1
 [p 34462179 9 0 666 l1].
Local Definition w12 : N := num s1
 [p 34462179 10 0 658 l1].
Local Definition w13 : N := num s1
 [p 34462179 11 0 650 l1].
Local Definition w14 : N := num s1
 [p 34462179 12 0 642 l1].
Local Definition w15 : N := num s1
 [p 34462179 13 0 634 l1].
Local Definition w16 : N := num s1
 [p 34462179 14 0 626 l1].
Local Definition w17 : N := num s1
 [p 34462179 15 0 618 l1].
Local Definition w18 : N := num s1
 [p 34462179 16 0 610 l1].
Local Definition w19 : N := num s1
 [p 34462179 17 0 602 l1].
Local Definition w20 : N := num s1
 [p 34462179 18 0 594 l1].
Local Definition w21 : N := num s1
 [p 34462179 19 0 586 l1].
Local Definition w22 : N := num s1
 [p 34462179 20 0 578 l1].
Local Definition w23 : N := num s1
 [p 34462179 21 0 570 l1].
Local Definition w24 : N := num s1
 [p 34462179 22 0 562 l1].
Local Definition w25 : N := num s1
 [p 34462179 23 0 554 l1].
Local Definition w26 : N := num s1
 [p 34462179 24 0 546 l1].
Local Definition w27 : N := num s1
 [p 34462179 25 0 538 l1].
Local Definition w28 : N := num s1
 [p 34462179 26 0 530 l1].
Local Definition w29 : N := num s1
 [p 34462179 27 0 522 l1].
Local Definition w30 : N := num s1
 [p 34462179 28 0 514 l1].
Local Definition w31 : N := num s1
 [p 34462179 29 0 506 l1].
Local Definition w32 : N := num s1
 [p 34462179 30 0 498 l1].
Local Definition w33 : N := num s1
 [p 34462179 31 0 490 l1].
Local Definition w34 : N := num s1
 [p 34462179 32 0 482 l1].
Local Definition w35 : N := num s1
 [p 34462179 33 0 474 l1].
Local Definition w36 : N := num s1
 [p 34462179 34 0 466 l1].
Local Definition w37 : N := num s1
 [p 34462179 35 0 458 l1].
Local Definition w38 : N := num s1
 [p 34462179 36 0 450 l1].
Local Definition w39 : N := num s1
 [p 34462179 37 0 442 l1].
Local Definition w40 : N := num s1
 [p 34462179 38 0 434 l1].
Local Definition w41 : N := num s1
 [p 34462179 39 0 426 l1].
Local Definition w42 : N := num s1
 [p 34462179 40 0 418 l1].
Local Definition w43 : N := num s1
 [p 34462179 41 0 410 l1].
Local Definition w44 : N := num s1
 [p 34462179 42 0 402 l1].
Local Definition w45 : N := num s1
 [p 34462179 43 0 394 l1].
Local Definition w46 : N := num s1
 [p 34462179 44 0 386 l1].
Local Definition w47 : N := num [(-491791) @ 0; (-45) @ 1963; (-163991) @ 7846; (-15) @ 9809; (-102467) @ 15693; (-75) @ 17653; (-15) @ 23536; 11 @ 31381]
 [p (-11487393) 44 0 370 [(1, 5, 1961); (1, -15, 3923); (262401, 1, 7847)]; p (-11774577825) 44 0 16061 [(1, 5, 1961); (1, -15, 3923); (1, -255, 7847)]].
Local Definition w48 : N := num s0
 [p 0x20cd3170cfbce3 42 0 354 l0].
Local Definition w49 : N := num s0
 [p 0x20cd3170cfbce3 40 1 338 l0].
Local Definition w50 : N := num s0
 [p 0x20cd3170cfbce3 38 2 322 l0].
Local Definition w51 : N := num s0
 [p 0x20cd3170cfbce3 36 3 306 l0].
Local Definition w52 : N := num s0
 [p 0x20cd3170cfbce3 34 4 290 l0].
Local Definition w53 : N := num s0
 [p 0x20cd3170cfbce3 32 5 274 l0].
Local Definition w54 : N := num s0
 [p 0x20cd3170cfbce3 30 6 258 l0].
Local Definition w55 : N := num s0
 [p 0x20cd3170cfbce3 28 7 242 l0].
Local Definition w56 : N := num s0
 [p 0x20cd3170cfbce3 26 8 226 l0].
Local Definition w57 : N := num s0
 [p 0x20cd3170cfbce3 24 9 210 l0].
Local Definition w58 : N := num [(-4918963) @ 0; (-225) @ 1964; (-45) @ 7847; (-1639715) @ 31382; (-75) @ 33346; (-15) @ 39229; (-2049589) @ 62764; (-375) @ 64726; (-75) @ 70609; (-15) @ 94144; 11 @ 125525]
 [p (-0xaef107aefe9a1) 20 9 178 [(1, 5, 1961); (1, -15, 3923); (1, -255, 7847); (1, -261375, 15691); (0x3f40d794153e8090001, 1, 31383)]; p (-0x2b7ac022c3ca970f593e9a1) 20 9 62941 [(1, 5, 1961); (1, -15,
 3923); (1, -255, 7847); (1, -261375, 15691); (1, -68317413375, 31383)]].
Local Definition w59 : N := num [24595485 @ 0; 1125 @ 1964; 225 @ 7847; 45 @ 31382; 15 @ 125525]
 [p 0x203aa9c17c689784ade2cf68053f187a61cccabce3 16 7 146 [(1, 5, 1961); (1, -15, 3923); (1, -255, 7847); (1, -261375, 15691); (1, -68317413375, 31383); (1, -0x3f40d79411447e4ffff, 62763)]].
Local Definition g22 : Z := Z.of_N d_gd + law [(-15) @ 2]
 [].
Local Definition g63 : Z := g22 + law [37 @ 2; (-13065) @ 3925; (-466005) @ 5884; 5696551 @ 7842; 14446605 @ 9804; (-8821933679) @ 11761; (-11079621675) @ 13724; 708595187459 @ 15681; 3459732495 @ 17652;
 (-1) @ 19617]
 [].
Local Definition g70 : Z := g63 + law [(-15) @ 3]
 [].
Local Definition g129 : Z := g70 + law [(-847) @ 0; (-2952327067) @ 19618; (-29523066045) @ 21578; 44284599045 @ 23541; 221422995225 @ 25502; 96363233746041 @ 27458; 240908077601235 @ 29420; (-0x522a096a2bf991)
 @ 31377; (-0x66b48bc19a63d5) @ 33340; 0x2bdd1c252d73b0fd @ 35297; 0x36d4632e5cac87 @ 37268; (-0x523e95faddfffd) @ 39231; (-883093336875) @ 41209; (-0x2bb13fad45effff1) @ 43152; (-15012586726875) @ 45133;
 45037760180625 @ 47095; 225188800903125 @ 49056; (-1) @ 51001]
 [].
Local Definition g135 : Z := g129 + law [(-105) @ 0]
 [].
Local Definition g247 : Z := g135 + law [37 @ 1; 0x15de20f5e1333a1e8d @ 50998; 0x6d56a4cd6600003d53 @ 52959; (-0xa401f7341900005b05) @ 54922; (-0x33409d4047d0001c719) @ 56883; (-0x57210b53ad47fffd11b89)
 @ 58839; (-0xd9d29c513133fff2391d3) @ 60801; 0x51aefa9e72737fdf22bf991 @ 62758; 0x661ab9460f105fd6b9a63d5 @ 64721; (-0x2b9b69cb4119a8f5b1d73b0fd) @ 66678; (-0x3682443e116013331c8ac87) @ 68649; 0x1470d9974684072200e20c9
 @ 70614; 0x66343ff4609423aa049c343 @ 72575; 0x2b6fce6175d88f6b9f22b6091 @ 74533; 0x6c9783f3a69d668d0dd6c719 @ 76499; (-0x5171a2f6bcf60c6b7bafaee387) @ 78455; (-0xcb9c1768d8671f0cb5379c6e2d) @ 80417; (-0xadeb008b0c6e9870d3096d4c9c51)
 @ 82374; (-0xd965c0adcf8a3e8d07cbc19a7695) @ 84337; 0x518628412dd3d77a3c54252d73b0fd @ 86294; 0x65e7b2517948cd58cb692e5cac87 @ 88265; 0x569e8ac540b114aeb58601487fffd @ 90226; 0x362316bb486eaced3173c0cd5
 @ 92206; (-0x5134a218eca603a2c2187545effff1) @ 94149; (-0x196072a7c9f3e122dca7a4a5db) @ 96130; 0x56b43267f20141316c287d5191 @ 98092; 0x1b184fc07ba0645f71cca7297d5 @ 100053; (-0x28a477a0b970967bf74e7f1900000003)
 @ 101996; (-1) @ 113763]
 [p (-0x28e1b32e8a7619c0291) 2 0 103989 [(5, 17, 1963)]; p (-0xd92f07e73f9368ccda25) 2 0 107913 [(1, -3, 1962)]; p 0xcb9c1768cb9a32400c82b 2 0 111836 []].
Local Definition g464 : Z := g247 + law [(-135) @ 1]
 [].
Local Definition g516 : Z := Z.of_N d_gd + Z.shiftl g464 126169 + law [(-0xa8e3ae1bcc91908eaeb39878e4fd9af9630bc968f7bedfdbc75d2666666666666672fe64f) @ 0; (-17949) @ 1962; 2559 @ 3927; 15 @ 5884; 81869
 @ 7847; 15 @ 9809; 102467 @ 15693; 75 @ 17653; 15 @ 23536; (-61) @ 31381; (-477) @ 126169; (-0xace681de6ee1d53adcf135b2666666b2c9d3) @ 239931; (-0x1b04044ac15349513285b063e000000004041) @ 241893; 0x2886067021fcedf9cbc88895d000000005b05
 @ 243856; 0xca9e2030a9f0a5e0faeaaaed100000001c719 @ 245817; 0x1587336b920e5e6cb442888f967fffffffd116d9 @ 247773; 0x35d2008ced23ec0fc2a65566f83fffffff2391d3 @ 249735; (-0x142ec034d8ed7885e8fe60069d17fffffdf22bf991)
 @ 251692; 1 @ 252342; (-0x193a70420f28d6a7633df808445dfffffd6b9a63d5) @ 253655; 0xac64a9c3679710227b7cc98dd32cfffff5b1d73b0fd @ 255612; 0xd77dd434417cd42b1a5bfbf147f83ffff31c8ac87 @ 257583; (-0x50cf2f93988ecf9029e27e7a7afd17ffea00e20c9)
 @ 259548; (-0x1940bede1faca0dd0d16c786466f177ff92049c343) @ 261509; (-0xabb84519a42f791259014cc44559d300149f22b6091) @ 263467; (-0x1ad4cacc01a76aeadde833feaad608f80338dd6c719) @ 265433; 0x141f9819013d9030266e26ff002086b9fa85bafaee387
 @ 267389; 0x324efc3e8319e8786013617d805150d0f24e5379c6e2d @ 269351; 0x2af8e2574fde8e2f096a32b576cc84c2d522a096d4c9b61 @ 271308; 0x35b71aed23d631bacbc4bf62d47fa5f38a6b48bc19a7695 @ 273271; (-0x1424aa18ed7052a60c69c7c50fafde3b543dd1c252d73b0fd)
 @ 275228; (-0x192dd49f28cc674f8f8439b6539bd5ca294d4632e5cac87) @ 277199; (-0x1566f4ba7c4757d06d30644160aadc1f054f05a81487fffd) @ 279160; (-0xd6058f48dac96e2443e3ea8dc6ac993635163890cd5) @ 281140; 0x1410856ed482e253665d5dfd4aa02e5d18e993fad45effff1
 @ 283083; 0x64529b2a268e6ba0ffd2d5f27520e7d17c8fe3e625db @ 285064; (-0x156c4e77aae669a6614bb05a710306d610e908bb27191) @ 287026; (-0x6b1d88565680103fe67a71c4350f222e548d2ba7c37d5) @ 288987; 0x141589903038030bfb36f554c9f2d668ac162990a1eccc5e17b
 @ 290929; 0x646bafd0f1180f3be812caa7f1be300b5c6ecfd3299ffffc2ad @ 292890; 0x1556e229333b833cbaea64aa169203cf38ef4e51341900005b05 @ 294853; 0x6ab26ace0029902fa693f75270da130c1cac8796047d0001c719 @ 296814;
 (-0x5005d01a801f2c23bceef97dd4a38e490da84d9c452b80002ee477) @ 298770; (-0xc80e8842404dee5958556fba9398e3b6a224c206acecc000dc6e2d) @ 300732; 0x55710a5f99c781a0a02c05dbbe8c1b3313869e7c2f58c80215a593af @
 302689; 0x6acd4cf780396208c8370752ae2f21ffd868461b3b2efa029465cb0b @ 304652; (-0x280cfcdcd01584c34b14a2bf0151acbff0d20405267a6570a4e28c4f03) @ 306609; (-0x32103c14041ae5f41dd9cb6ec1a617efed0685067018feccce375379)
 @ 308580; (-0x551b99553a2dba1eff8bd9d5e2cd8f17e81707cad93a00e4401c418d5) @ 310540; (-0xd4c4ff551172514d7edda096b701e5bbc439937b1f11023aa049c343) @ 312506; 0x27e4efdff3456f3e87c98e1c42505b1330e132012153eb09460dd49f6f
 @ 314464; 0x63bc57afe02d961c5377e346a5c8e3affa32fd02d351cb972f22938e7 @ 316430; (-0x5530e03b8f7c458d874bbccc5846427ba66b34a3aa96399948450511c79) @ 318386; (-0xd4fa3094e6b6ade1d23d57fedcafa635200c03992a778fff34ac86391d3)
 @ 320348; 0x4fddd237d6848134aed700ff92c1de53fba8d9ee95c62a410d3096d4c9c51 @ 322305; 0x63d546c5cc25a181da8cc13f777255e8fa93106a3b37b4d1507cbc19a7695 @ 324268; 0x54dbaf5b53ecc947f9c4710f8bedfc392abe6a003071f74dfc3abdad28c4f03
 @ 326225; 0x6a129b3228e7fb99f8358d536ee97b47756e04803c8e75217b496d1a35379 @ 328196; (-0x27c6fa32cf56fe59bd1414ff49978e3ad3d6988a539832078e58601487fffd) @ 330157; (-0x18dc5c5fc1965ef8162c8d1f8dfeb8e4c4661f56743f1f44b8f73c0cd5)
 @ 332137; (-0xa9e221bf35bf1870dd134ba35c6e47b6b49a9badf9fe6716e4ecf157420001d1) @ 334075; (-0x1a8b5545e065dbd1a28b03d186713b348c3828532f0fc01b93c505b5a25) @ 336061; 0x4fa1ffd1a1319374e7a10b749353b19da3ff4b5283ece6762debf82ae6f
 @ 338023; 0x18e29ff1825f7e14886253946e0a2781433fc789c93a0804ee59bd8d682b @ 339984; 0x549c1fcebb44acac361b1c2bdc88ecb7868b7eda9ed4d399986e4ff1900000003 @ 341927; 3 @ 353692; 1 @ 365458]
 [p (-225243) 8 3 2043 [(1, -3, 1962)]; p 675729 8 3 5966 [(5, 17, 1963)]; p 57436965 8 3 9890 [(1, -3, 1962)]; p (-287184825) 8 3 13813 [(3, -41, 1960)]; p 58872889125 8 3 17734 [(1, -3, 1962)]; p (-176618667375)
 8 3 21657 [(5, 17, 1963)]; p (-15012586726875) 8 3 25581 [(1, -3, 1962)]; p 225188800903125 8 3 29504 []; p 0x28e1b32e8a7619c0291 2 0 343920 [(0xa68b781b4f45a4920b993f8ac362048005, -0xf9d13428f6e876db1165df50251306bfef,
 1963)]; p (-0xd92f07e73f9368ccda25) 2 0 347844 [(0xeb1f40268e07f764c51495f113d5abfff, -0x323557083ba9b37eda15baaf7ae6f60ffd, 1962)]; p 0xd4fa3094d952fcd707377681d2d35bd186b30a01815e7933f0c7d5 2 0 351767
 []; p (-0xa19e5f2726f48138251713ef9b0f12118fd6f) 4 1 353741 [(1, 5, 1961); (1, 17, 3924)]; p 0xa0fcc0c7ffcd8cb6ecf1fcdbab7402ff7e47191 4 1 361588 [(1, 5, 1961)]].
Local Definition g670 : Z := g516 + law [(-31) @ 2; 819855 @ 31383; 75 @ 33346; 15 @ 39229; (-7) @ 62763]
 [p 0xaef107aefe9a1 8 3 31465 l0].
Local Definition g880 : Z := g670 + law [1 @ 5; 4099185 @ 62763; 375 @ 64726; 75 @ 70609; 15 @ 94144; (-1) @ 125529]
 [p 0x2b7ac022c3ca970f593e9a1 8 3 62845 [(1, 5, 1961); (1, -15, 3923); (1, -255, 7847); (1, -261375, 15691); (1, -68317413375, 31383)]].
Local Definition g1329 : Z := g880 - Z.shiftl g880 365456 + law [(-49190577) @ 0; (-1125) @ 1965; (-225) @ 7848; (-45) @ 31383; (-5) @ 125526; (-287) @ 365454; (-8198475) @ 490983; (-375) @ 492947; (-75)
 @ 498830; (-15) @ 522365; (-20496139) @ 616508; (-1875) @ 618471; (-375) @ 624354; (-75) @ 647889; (-0x2000000000000) @ 730862; (-15) @ 742032; 11 @ 867557]
 [p (-0xabe3895d422dd2c39f64522ac6a5d7e209998e9a1) 8 3 82 [(1, 5, 1961); (1, -15, 3923); (1, -255, 7847); (1, -261375, 15691); (1, -68317413375, 31383); (1, -0x3f40d79411447e4ffff, 62763); (0x3d10a57ee9bb7481b5049f17e585e80a29155f07fa0a83d29dd5fef765b99f8d2d900000001,
 1, 490983)]; p (-0x29f9ade5ab38eb479b19bea4a14e6d0e7a59e507c82058171287e7368c4d01d274dec049998e9a1) 8 3 616589 [(1, 5, 1961); (1, -15, 3923); (1, -255, 7847); (1, -261375, 15691); (1, -68317413375, 31383);
 (1, -0x3f40d79411447e4ffff, 62763); (1, -0xfa0fa876012630f8c869799f8d2d8ffffffff, 125527)]].
Local Definition w60 : N := Z.to_N g1329.
Local Open Scope N_scope.
Definition at1330 : lscfg := (((C, reps [] ++ startEnd 298, S1, reps [times 1 [a w0; b 7];
 times 1954 [a 1; b 6];
 times 3 [a 1; b 3];
 times 1 [a 1; b 12; a 1; b 6; a 1; b 12; a w1; b 6; a w2; b 6; a w3; b 6; a w4; b 6; a w5; b 6; a w6; b 6; a w7; b 6; a w8; b 6; a w9; b 6; a w10; b 6; a w11; b 6; a w12; b 6; a w13; b 6; a w14; b 6;
 a w15; b 6; a w16; b 6; a w17; b 6; a w18; b 6; a w19; b 6; a w20; b 6; a w21; b 6; a w22; b 6; a w23; b 6; a w24; b 6; a w25; b 6; a w26; b 6; a w27; b 6; a w28; b 6; a w29; b 6; a w30; b 6; a w31; b
 6; a w32; b 6; a w33; b 6; a w34; b 6; a w35; b 6; a w36; b 6; a w37; b 6; a w38; b 6; a w39; b 6; a w40; b 6; a w41; b 6; a w42; b 6; a w43; b 6; a w44; b 6; a w45; b 6; a w46; b 6; a w47; b 6; a w48;
 b 6; a w49; b 6; a w50; b 6; a w51; b 6; a w52; b 6; a w53; b 6; a w54; b 6; a w55; b 6; a w56; b 6; a w57; b 6; a w58; b 6; a w59; b 6; a w60; b 6]]), reps [times 1 [TReg 433776 433774; TRun (a 126);
 TRun (b 6); TRun (a 30); TRun (b 6); TRun (a 6); TRun (b 12); TRun (a 1); TRun (b 2)]]), []).
End lin3z09_at1330.
