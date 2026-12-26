From L3 Require lin3e257_budget lin3e257_gate.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e257_gate lin3e257_budget.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition input := (Z*fields)%type.
Definition moveR d (z:input) : input :=
 (scaleR d (fst z),localNext d (fst z) (snd z)).
Definition atR d j := Nat.iter j (moveR d).
Definition blankSlot (v:option N) := match v with Some _=>Some 0%N | None=>None end.
Definition shapeR (z:input) : input :=
 let '(r,(n,_,a,b)):=z in (r,(n,0%N,blankSlot a,blankSlot b)).
Local Opaque lin3e257_div.token lin3e9_unit.KR outR scaleR lin3e27_merge.OGc lin3e27_merge.PEc lin3e227_upper.tollL lin3r13_psi.psi.
Lemma forget_six d z : atR d 6 (shapeR z)=atR d 6 z.
Proof. destruct z as [r [[[n G] [g|]] [b|]]];reflexivity. Qed.
Definition phaseR (v:fields) :=
 match v with
 | (_,_,None,None)=>0 | (_,_,Some _,None)=>1
 | (_,_,None,Some _)=>2 | (_,_,Some _,Some _)=>3 end.
Definition markers (v:fields) := let '(n,_,_,_):=v in n.
Definition added a j := (j+(1-a mod 2))/2.
Definition stub n a : fields :=
 match a with
 | 0=>(n,0%N,None,None)
 | 1=>(n,0%N,Some 0%N,None)
 | 2=>(n,0%N,None,Some 0%N)
 | _=>(n,0%N,Some 0%N,Some 0%N)
 end.
Lemma markers_at d r v j :
 markers (snd (atR d j (r,v)))=markers v+added (phaseR v) j.
Proof.
 revert r v. induction j as [|j IH];intros r [[[n G] [g|]] [b|]].
 all:try (change (n=n+0);lia).
 all:unfold atR;rewrite Nat.iter_succ_r;fold (atR d j);unfold moveR at 1;
    rewrite IH;cbn [fst snd localNext phaseR markers].
 all: first [change (n+(j+1)/2=n+(S j+0)/2);rewrite Nat.add_0_r,Nat.add_1_r;reflexivity
            |change (S n+(j+0)/2=n+(S j+1)/2);rewrite Nat.add_0_r].
 all:replace (S j+1) with (j+1*2) by lia;rewrite Nat.div_add by lia;lia.
Qed.
Lemma phase_at d r v j :
 phaseR (snd (atR d j (r,v)))=(phaseR v+j) mod 4.
Proof.
 revert r v. induction j as [|j IH];intros r [[[n G] [g|]] [b|]].
 all:try reflexivity.
 all:unfold atR;rewrite Nat.iter_succ_r;fold (atR d j);unfold moveR at 1;
    rewrite IH;cbn [fst snd localNext phaseR].
 all:try (f_equal;lia).
 replace (3+S j) with (0+j+1*4) by lia. rewrite Nat.mod_add by lia. reflexivity.
Qed.
