(* lin3ya4_shortg, by hand (stage lin3ya4): THE CHECKER over lin3ya4_short: the child level whose root leaves the shorter child behind (C = 1 mod 4).  Row two and the rows from three up are the tests of lin3ya4_prod, shared.
   missSound : what a stop test has to give here;  missAll : CrossOne (whole band), CrossThree, CrossFour (lean too), CrossTwo lean, MergeTwo full.
   rootSound : what a root test has to give;  shortT : lin3exk_levels.shortT, the one there is (its numbers are 1600 bits wide: beyond that it refuses, it is never wrong).
   NOT here, each for one missing lemma (its stop over missRear): MergeTwo with the shorter child, MergeFour full, the wide and strip stops, plain CrossTwo.
   No level, no step bound. *)
From BusyCoq Require BB62 TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3w48_fast lin3e221_loop lin3e699_guard lin3e35_kap lin3y03_num lin3ya0_z_y03_num lin3y03_level lin3ya0_z_y03_level lin3xe2_num lin3xs4_reg.
From L3 Require lin3ya0_width lin3xs4_kid lin3xs4_over lin3xh0_reg lin3e83_law lin3e671_law lin3e787_stop lin3exk_law lin3exk_levels lin3xe4_stop lin3xe4_law lin3xu3_back lin3xu3_kid lin3xu6_exit lin3xu6_reg lin3xu6_branch lin3e668_law lin3ya8_z_xs4_kid lin3e699_pin lin3xu6_stop lin3xm8_stop lin3xp1_stop lin3xp1_site lin3e700_space lin3e705_end lin3x04_stop lin3xv2_kid
 lin3ya0_z_xp1_reg lin3ya0_z_xm8_reg lin3ya8_z_xu3_kid lin3ya8_z_xu5_kid lin3ya8_z_xu6_kid lin3ya4_short lin3ya4_rows lin3ya4_prop lin3v05_end lin3i22_rear lin3e690_price.
From L3 Require Import lin3ya0_free lin3ya4_prod.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation pK := lin3e83_law.pK.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Notation lineStep := lin3ya8_z_xs4_kid.lineStep.
Definition missStop : Type := nat->stopKind->Z->bool.
Definition missSound (st:missStop) : Prop := forall n z,let k:=level n in k=z+7 -> k mod 4=0 -> (64<=pK k)%Z -> rootDate k mod 2=1 -> lin3xe4_stop.early k -> forall s Q,st k s Q=true -> exists hh cb,lin3ya4_short.MissK n hh cb.
Definition rootTest : Type := nat->Z->bool.
Definition rootSound (rt:rootTest) : Prop := forall k C,7<=k -> (4<=C)%Z -> Z.even C=false -> rt k C=true -> Z.of_nat (rootDate k)=C /\ lin3exk_law.shorted k.
Definition shortG (st:missStop) (rt:rootTest) (n0 z:nat) (t:ProdLevel) : bool := let k:=level (S n0) in let X:=scaleT k in let F:=((pC t-12)/4)%Z in
 Nat.eqb k (z+7) &&& Nat.leb 1 z &&& Nat.eqb (k mod 4) 0 &&& (64<=?X)%Z &&& (12<=?pC t)%Z &&& (pC t mod 4=?1)%Z &&& st k (pS t) (pQ t) &&& rt k (pC t) &&&
 twoK k X F (fst (pTwo t)) (snd (pTwo t)) &&& lin3ya4_rows.tailK k z X (fst (pTwo t)) (pRows t).
Theorem short_step st rt : missSound st -> rootSound rt -> forall n0 z t (src:Q*tape),c0 -[tm]->+ src -> entryF n0 z src -> shortG st rt n0 z t=true -> lineStep (S n0) z src.
Proof.
 intros Ss Rs n0 z t src Start Nx H. unfold shortG in H. cbv zeta in H. set (k:=level (S n0)) in *.
 do 9 (apply both in H;let A:=fresh "A" in destruct H as (H & A)). (* H k, A7 z, A6 route, A5 scale, A4 12, A3 mod, A2 stop, A1 root, A0 two, A rows *)
 apply Nat.eqb_eq in H,A6. apply Nat.leb_le in A7. apply Z.leb_le in A5,A4. apply Z.eqb_eq in A3. rewrite <-(scale_ok k) in A5. assert (K:7<=k) by (clear -H;lia).
 assert (Ev:Z.even (pC t)=false).
 { rewrite Zeven_mod. pose proof (Z.div_mod (pC t) 4 ltac:(discriminate)) as D. rewrite A3 in D. rewrite D. replace (4*(pC t/4)+1)%Z with (1+(2*(pC t/4))*2)%Z by ring. rewrite Z_mod_plus_full. reflexivity. }
 destruct (Rs k (pC t) K ltac:(clear -A4;lia) Ev A1) as (V & Sh). destruct (sizes_k (S n0) z H) as (C12 & _ & Cq & _).
 assert (M:rootDate k mod 4=1) by (apply Nat2Z.inj;rewrite Nat2Z.inj_mod,V;exact A3). assert (Od:rootDate k mod 2=1) by exact (odd_of _ _ M (or_introl eq_refl)).
 destruct (two_kid (S n0) z _ _ _ H (final_ok k (pC t) A4 V) A0) as (E2 & S2 & (mg & f3 & Mg & Two) & _).
 destruct (Ss (S n0) z H A6 A5 Od (lin3xu3_back.early_short k K Od Sh) _ _ A2) as (hh & cb & Mi).
 exact (lin3ya4_short.short_product n0 z hh cb mg f3 src H A6 A7 C12 Cq M Sh Mi Two (lin3ya4_rows.rows_kid (S n0) z _ _ H E2 S2 A mg f3 _ _ Mg) Start Nx).
Qed.
Definition shortAny (st:missStop) (rt:rootTest) (n0 z:nat) (t:lin3xh0_reg.anyLevel) : bool :=
 match t with lin3xh0_reg.Reg r => shortG st rt n0 z (lin3xs4_over.prodOf r) | lin3xh0_reg.Uni r => shortG st rt n0 z (lin3xs4_over.prodOfU r) | _ => false end.
Theorem shortAny_kid st rt : missSound st -> rootSound rt -> kidSoundF (shortAny st rt).
Proof. intros Ss Rs. apply kid_seam. intros n0 z t src St En T _. destruct t as [r|r|r];cbn [shortAny] in T;[|discriminate T|];exact (short_step st rt Ss Rs n0 z _ src St En T). Qed.
Lemma short_route st rt n0 z t : shortG st rt n0 z t=true -> level (S n0) mod 4=0.
Proof. intro H. unfold shortG in H. cbv zeta in H. do 7 (apply both in H;destruct H as (H & _)). apply both in H. exact (proj1 (Nat.eqb_eq _ _) (proj2 H)). Qed.
Theorem shortAny_reg st rt : regSoundF (shortAny st rt).
Proof. intros n0 z t src St En T M. exfalso. destruct t as [r|r|r];cbn [shortAny] in T;[|discriminate T|];exact (M (short_route st rt n0 z _ T)). Qed.
(* INSTANCES *)
Definition missAll : missStop := fun k s Q => if lin3xu3_kid.stopF s &&& stopT k s Q then true else if lin3ya0_z_xp1_reg.oneAnyT k Q then true else if stopT k FourLean Q then true else
 lin3ya0_z_xm8_reg.twoLeanT k Q &&& (1<=?Q)%Z &&& ltT k Q (15*1021) 4.
Theorem miss_all : missSound missAll.
Proof.
 intros n z k Kz K4 Pk Od Ea s Q H. assert (K:7<=k) by (clear -Kz;lia). pose proof (lin3xv2_kid.occ_gap_always k K Pk Od) as Og.
 assert (Old:forall s0,lin3xu3_kid.stopF s0=true -> stopP k s0 -> exists hh cb,lin3ya4_short.MissK n hh cb).
 { intros s0 F SP. do 2 eexists. split;[exact (lin3xs4_kid.sizes_of n s0 K)|exact (lin3ya8_z_xu3_kid.stop_missF n z s0 Kz K4 Pk F SP Od Ea Og)]. }
 unfold missAll in H. destruct (lin3xu3_kid.stopF s &&& stopT k s Q) eqn:E1;[apply both in E1;destruct E1 as (F & St);exact (Old s F (proj2 (stop_ok k s Q K St)))|].
 destruct (lin3ya0_z_xp1_reg.oneAnyT k Q) eqn:E2.
 { destruct (lin3ya0_z_xp1_reg.one_any_ok k Q K E2) as (_ & St). destruct (lin3ya8_z_xu5_kid.one_parts n z Kz K4 St) as (_ & Cb & U & Ex). do 2 eexists.
   refine (lin3ya4_short.miss_of n _ _ _ K K4 Pk Od Ea (lin3xs4_kid.sizes_of n One K) Cb U Ex _). intros rear c (Test & Site). unfold lin3xp1_stop.oneAnyP in St. fold k in Test,Site. rewrite St in Test,Site.
   exact (lin3xp1_site.tail_one_any n _ rear c (lin3e700_space.room_to_cross n K) Test Site). }
 destruct (stopT k FourLean Q) eqn:E3.
 { destruct (proj2 (stop_ok k FourLean Q K E3)) as (Stop & Hi). destruct (Z_lt_le_dec (15*256*1021*1021*lin3e699_pin.measured k (lastTurn k)) (4*2^pK k)) as [Lo|Lo].
   - do 2 eexists. exact (lin3ya4_short.miss_of n _ _ _ K K4 Pk Od Ea (lin3xs4_kid.sizes_of n Four K) (lin3ya8_z_xu6_kid.four_cb n) (lin3ya8_z_xu6_kid.four_turns n z Kz)
       (lin3ya8_z_xu6_kid.four_exit_kid n K K4 (conj Stop (conj Lo Hi))) (fun rear c=>lin3xu6_reg.four_site_any n rear c K (conj Stop (conj Lo Hi)))).
   - exact (Old Four eq_refl (conj Stop (or_intror (lin3xu6_branch.four_low _ _ Lo)))). }
 do 2 (apply both in H;let A:=fresh "A" in destruct H as (H & A)). apply Z.leb_le in A0. destruct (lin3ya0_z_xm8_reg.two_lean_ok k Q K H) as (V & Stop & Hi).
 apply (lt_ok k Q K A0) in A;[|discriminate|discriminate]. assert (Lo:(15*1021*lin3e699_pin.measured k (lastTurn k)<4*2^pK k)%Z) by (replace (lastTurn k) with (Z.to_nat Q) by (rewrite <-V;apply Nat2Z.id);exact A).
 do 2 eexists. exact (lin3ya4_short.miss_of n _ _ _ K K4 Pk Od Ea (lin3xs4_kid.sizes_of n Two K) (lin3ya8_z_xu6_kid.two_cb n) (lin3ya8_z_xu6_kid.two_turns n z Kz)
   (lin3ya8_z_xu6_kid.two_exit_kid n K K4 (conj Stop (conj Lo Hi))) (fun rear c=>lin3xu6_reg.two_site_any n rear c K (conj Stop (conj Lo Hi)))).
Qed.
Theorem short_root : rootSound lin3exk_levels.shortT.
Proof. intros k C K C4 Ev H. exact (lin3exk_levels.short_level k C K C4 Ev H). Qed.
End WidthS.
