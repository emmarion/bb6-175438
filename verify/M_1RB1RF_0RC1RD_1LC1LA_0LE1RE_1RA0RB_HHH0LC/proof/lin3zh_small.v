From L3 Require Import b2_to_s3_walk b2_to_s4_sim c4_to_z09_eng c6_to_z09_h2 d27_to_s14_ffast e47_to_s17_sim e4_to_s17_fast r2_to_r6_sym
 s14_to_zh_engine z09_to_zh_pack.
(* Evaluate the scripts from the blank tape to the opening of level 4.
   Instructions may try one rule or a sequence of alternatives. Failure
   leaves the configuration unchanged. *)
From BusyCoq Require BB62 TM.
From L3 Require lin3r4_loc lin3s7_blk.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3b1_jump lin3b2_sim.
Import lin3r_rules lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_shift lin3s4_sim lin3s14_ltape lin3s14_lmove lin3s11_tape lin3s10_lm lin3s21_fold
 lin3z09_m9 lin3z09_eng lin3zh_engine.
From Coq Require Import Lia List NArith Bool.
Import lin3e47_frame lin3c6_eng lin3s11_frame lin3z09_fd lin3z09_crossy lin3zh_pack.
Import ListNotations.
(* a jump is tried on a tape written out only when 12 runs follow: a shorter one could grow without end *)
Fixpoint longer (n:nat) (l:list run) : bool := match n,l with O,_ => true | S m,_::t => longer m t | _,[] => false end.
Definition jump : lsmac := fun x => let '(((_,_,_,r),Z),_) := x in match Z with [] => if longer 12 r then m9Y x else None | _ => m9Y x end.
Lemma jump_ok : LSound jump.
Proof.
 intros x y k. unfold jump. destruct x as [[[[[q l] s] r] Z] ZL]. destruct Z;[destruct (longer 12 r);[|discriminate]|];intro H;rewrite m9Y_eq in H;exact (m9L_sound _ _ _ H).
Qed.
(* fbLR, with a test for a non-empty run that stops at the first one *)
Fixpoint nz (l:list run) : bool := match l with [] => false | (_,N0)::t => nz t | _ => true end.
Lemma nz_eq l : nz l = lin3s14_fb.hasNZ l.
Proof. induction l as [|[b [|p]] t IH];[reflexivity|exact IH|reflexivity]. Qed.
Definition fbY : lsmac := fun x => let '((c,Z),ZL) := x in let '(q,LL,s,RR) := c in
 if nz LL then if lin3s14_rmac2.rlen 2 RR then if nz RR then
  match (if is_wc c then macro c else match (if nz (snd (takeP Pwin LL)) then if lin3s14_rmac2.shiftOK c then shift c else None else None) with Some r => Some r | None => macro c end)
  with Some (c',k) => Some (((c',Z),ZL),k) | None => None end else None else None else None.
Lemma fbY_eq x : fbY x = lin3s15_lift.fbLR x.
Proof.
 destruct x as [[[[[q LL] s] RR] Z] ZL]. unfold fbY,lin3s15_lift.fbLR,lin3s15_lift.fb2. rewrite !nz_eq.
 destruct (lin3s14_fb.hasNZ LL),(lin3s14_rmac2.rlen 2 RR),(lin3s14_fb.hasNZ RR);cbn [andb];try reflexivity.
 destruct (is_wc _);[reflexivity|]. destruct (lin3s14_fb.hasNZ _),(lin3s14_rmac2.shiftOK _);reflexivity.
Qed.
Lemma fbY_ok : LSound fbY.
Proof. intros x y k H. rewrite fbY_eq in H. exact (lin3s15_lift.fbLR_sound x y k H). Qed.
Definition onBare (m:mac) : lsmac := fun x => match x with ((c,[]),[]) => match m c with Some (c',k) => Some (((c',[]),[]),k) | None => None end | _ => None end.
Lemma onBare_ok m : MSound m -> LSound (onBare m).
Proof.
 intros Hm [[c Z] ZL] [[c' Z'] ZL'] k. destruct Z;[|discriminate]. destruct ZL;[|discriminate]. cbn [onBare].
 destruct (m c) as [[c1 k1]|] eqn:E;[|discriminate]. intro H. injection H as <- <- <- <-. rewrite !lin3s14_ltape.sdenL_nil,!lin3s11_tape.sden_nil. exact (Hm _ _ _ E).
Qed.
(* m on the tape with the trains of 64 and more on the right packed; what is left of them is written out again *)
Definition packed (m:lsmac) : lsmac := fun x => let '(((q,LL,s,RR),Z),ZL) := x in let '(R1,Z1) := lin3s19_end.splitRuns (finT 64 (foldR 64 RR [])) in
 match m (((q,LL,s,R1),Z1++Z),ZL) with
 | Some ((((q2,L2,s2,R2),Z2),ZL2),k) => let d := (length Z2-length Z)%nat in Some ((((q2,L2,s2,R2++matI (firstn d Z2)),skipn d Z2),ZL2),k)
 | None => None end.
Lemma matI_app a b : matI (a++b) = matI a++matI b.
Proof. induction a as [|[r|p M] a IH];[reflexivity|..];cbn [app matI];rewrite IH;[reflexivity|apply app_assoc]. Qed.
Lemma norm_LB a b a' b' k : LB (sdenL a) (sdenL b) k -> norm a' = norm a -> norm b' = norm b -> LB (sdenL a') (sdenL b') k.
Proof. rewrite <-!norm_den. intros H -> ->. exact H. Qed.
Lemma packed_ok m : LSound m -> LSound (packed m).
Proof.
 intros Hm [[[[[q LL] s] RR] Z] ZL] y k. unfold packed. pose proof (lin3s19_end.splitRuns_spec (finT 64 (foldR 64 RR []))) as E.
 rewrite finT_mat,foldR_mat in E. cbn [matI] in E. rewrite app_nil_r in E.
 destruct (lin3s19_end.splitRuns _) as [R1 Z1]. cbn [fst snd] in E. destruct (m _) as [[[[[[[q2 L2] s2] R2] Z2] ZL2] j]|] eqn:M;[|discriminate].
 intro H. injection H as <- <-. apply Hm in M.
 apply (norm_LB _ _ _ _ _ M);unfold norm;[rewrite E,matI_app,app_assoc|rewrite <-app_assoc,<-matI_app,firstn_skipn];reflexivity.
Qed.
(* Each instruction carries the soundness proof of the move it requests.
   The script chooses which move to try and how often. *)
Module Script.
Record move := Move { act : lsmac; sound : LSound act }.
Definition prefer a b := Move _ (orF_sound _ _ (sound a) (sound b)).
Record instruction := Run { op : move; count : positive; expand : bool }.
Definition once a := Run a 1 true.
Definition many a p := Run a p false.

Definition tick := Move _ (onBare_ok _ lin3e1b_sim9.move9_sound).
Definition localMove := Move _ (onBare_ok _ lin3r4_loc.try_loc_sound).
Definition hop := Move _ jump_ok.
Definition walk := Move _ walkY_sound.
Definition longHop := Move _ m9LY_sound.
Definition frame := Move _ e_loc_sound.
Definition child := Move _ childY_sound.
Definition peel := Move _ peelT_sound.
Definition fall := Move _ fbY_ok.
Definition near := prefer hop (prefer longHop (prefer walk frame)).
Definition basic := prefer localMove tick.
Definition fallback := prefer peel (prefer fall (prefer (Move _ lin3s14_fb.m9fbL_sound) basic)).

Definition Start p := Run (prefer walk basic) p true.
Definition Explore := many (prefer child (prefer near basic)).
Definition Search := many (prefer near basic).
Definition Extend := many (prefer near fallback).
Definition Jump := many hop.
Definition Long := many longHop.
Definition Call := many child 1.
Definition Walk := many walk 1.
Definition Frame := many frame.
Definition Locate := many localMove.
Definition Step := many tick.
Definition Fall := many fall.
Definition Fast := many (prefer hop (prefer walk basic)).

Definition Descend := once (Move _ (fo_sound _ fd300Y_sound)).
Definition Read := once walk.
Definition Resume := once (Move _ e_m9Y_sound).
Definition Find := once frame.
Definition Back := once (Move _ e_fb_sound).
Definition Child := once child.
Definition Peel := once peel.
Definition Scan := once (Move _ (vdescT_sound 64)).
Definition Chain := once (Move _ chainY_sound).
Definition Front := once (Move _ fd13Y_sound).
Definition Sweep := once (Move _ e_sw_sound).
Definition Pair := once (Move _ (vY_sound _ _ ddjT_sound)).
Definition Join := once (Move _ (fo_sound _ juncX_sound)).
Definition Absorb := once (Move _ (packed_ok _ absY_sound)).
Definition Cross := once (Move _ (evm_sound _ crossMoveY_sound)).
Definition Place := once (Move _ (evm_sound _ placeMoveY_sound)).
Definition Pack := once (Move _ (fo_sound _ walkY_sound)).
End Script.
Import Script.

Definition one (f:lsmac) (x:lscfg) := match f x with Some (y,_) => y | None => x end.
Fixpoint times (f:lsmac) (p:positive) (x:lscfg) : lscfg := match p with xH => one f x | xO p => times f p (times f p x) | xI p => times f p (times f p (one f x)) end.
Lemma one_ok f x : LSound f -> ev x (one f x).
Proof. intro F. unfold one. destruct (f x) as [[y k]|] eqn:E;[exact (step_ok _ _ _ _ F E)|apply evstep_refl]. Qed.
Lemma times_ok f p : LSound f -> forall x, ev x (times f p x).
Proof.
 intro F. induction p as [p IH|p IH|];intro x;cbn [times];[exact (evstep_trans _ _ _ _ (one_ok f x F) (evstep_trans _ _ _ _ (IH _) (IH _)))|exact (evstep_trans _ _ _ _ (IH _) (IH _))|exact (one_ok f x F)].
Qed.
Definition bare (x:lscfg) : lscfg := match x with ((_,[]),[]) => x | _ => ((norm x,[]),[]) end.
Lemma bare_ok x : ev x (bare x).
Proof.
 assert (H:sdenL x=sdenL ((norm x,[]),[])) by (rewrite lin3s14_ltape.sdenL_nil,lin3s11_tape.sden_nil,norm_den;reflexivity).
 unfold bare. destruct x as [[c Z] ZL]. destruct Z,ZL;try apply evstep_refl;unfold ev;rewrite <-H;apply evstep_refl.
Qed.
Definition perform (b:bool) i x :=
 let y:=times (act (op i)) (count i) x in
 if (b && expand i)%bool then bare y else y.
Fixpoint runS (b:bool) (sc:list instruction) (x:lscfg) : lscfg :=
 match sc with [] => x | i::t => runS b t (perform b i x) end.
Theorem runS_ok b sc : forall x,sdenL x -[tm]->* sdenL (runS b sc x).
Proof.
 induction sc as [|i t IH];intro x;cbn [runS];[apply evstep_refl|].
 refine (evstep_trans _ _ _ _ _ (IH _)).
 pose proof (times_ok _ (count i) (sound (op i)) x) as Step.
 unfold perform. destruct (b && expand i)%bool;[exact (evstep_trans _ _ _ _ Step (bare_ok _))|exact Step].
Qed.
